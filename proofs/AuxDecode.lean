import AuxWeight
namespace Unary

theorem triplesCat (b : Int) (w v : List Int)
    (hw : triples b w) (hv : triples b v) : triples b (w++v) := by
  match w with
  | [] => exact hv
  | [_] | [_,_] => simp [triples] at hw
  | x::y::z::w =>
    rw [triples] at hw
    exact ⟨hw.1,triplesCat b w v hw.2 hv⟩

namespace Instance
variable (u : Instance)

theorem combine (p q : List Item) (hp : u.certified p) (hq : u.certified q) :
    u.certified (p++q) := by
  obtain ⟨v,hv,cv⟩ := hp
  obtain ⟨w,hw,cw⟩ := hq
  refine ⟨v++w,triplesCat _ _ _ hv hw,?_⟩
  intro x
  rw [List.map_append,cat,cv,cw,List.count_append,Int.natCast_add];omega

/-- Recover formal labels for one numerical group at a time. -/
private theorem recoverPacking (ts : List (List Int)) (items : List Item)
    (hg : groups u.B ts) (ok : ∀ a ∈ items, u.good a)
    (h : ts.flatten=items.map u.val) : u.certified items := by
  induction ts generalizing items with
  | nil =>
    have hi : items=[] := by simpa using h.symm
    subst items
    exact ⟨[],by simp [triples],by simp⟩
  | cons t ts ih =>
    rw [List.flatten_cons] at h
    have e : (items.take t.length).map u.val=t := by
      rw [List.map_take,← h,List.take_left]
    have d : ts.flatten=(items.drop t.length).map u.val := by
      rw [List.map_drop,← h,List.drop_left]
    have one := u.certifyGroup (items.take t.length) (fun a ha => ok a (List.mem_of_mem_take ha))
      (by rw [e];exact (hg t (by simp)).1)
    have rest := ih (items.drop t.length) (fun v hv => hg v (by simp [hv]))
      (fun a ha => ok a (List.mem_of_mem_drop ha)) d
    rw [← List.take_append_drop t.length items]
    exact u.combine _ _ one rest

private theorem bySite (is : List Nat) (x : Int) :
    ((is.flatMap u.site).map (u.weight x)).sum =
    2*((is.map u.z).map (hit x)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_append,cat,ih]
    simp only [site,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight]
    omega
private theorem tally (l : List Int) (x : Int) (hp : ∀ y ∈ l, 0<y) :
    (l.map (hit x)).sum=(l.count x:Int) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hp a (by simp)
    have ht := ih (fun y hy => hp y (by simp [hy]))
    rw [List.map_cons,List.sum_cons,ht,List.count_cons]
    simp only [hit,ha,and_true,beq_iff_eq]
    split <;> omega

/-- The weights of each source value in the doubled inventory are four times
    its original multiplicity. Equal labels at different sites are counted together. -/
theorem inventoryWeight (x : Int) :
    ((u.allItems++u.allItems).map (u.weight x)).sum=4*(u.items.count x:Int) := by
  have hz : hit x 0 = 0 := by simp [hit]
  have pos : ∀ y ∈ u.items, 0<y := by
    intro y hy
    have := u.sizes _ hy;have := u.hb;omega
  rw [List.map_append,cat,allItems,u.bySite,u.labelMap,labels,List.map_append,cat,
    List.map_replicate,hz,rept,tally _ x pos]
  omega

/-- Any exact packing of two copies of A recovers an ordinary source partition. -/
theorem auxPackingToThreePartition (hp : HasExactPacking (u.A++u.A) u.B) :
    threePartition u.items u.b := by
  obtain ⟨ts,perm,groupsOk⟩ := hp
  rw [A,← List.map_append] at perm
  obtain ⟨ys,py,eq⟩ := liftPerm u.val perm
  have ok : ∀ a ∈ ys, u.good a := by
    intro a ha
    apply u.allGood
    simpa using py.mem_iff.mp ha
  obtain ⟨w,hw,cw⟩ := u.recoverPacking ts ys groupsOk ok eq
  refine ⟨w,List.perm_iff_count.mpr ?_,hw⟩
  intro x
  have h := psum (py.map (u.weight x))
  rw [cw,u.inventoryWeight] at h
  omega

#print axioms inventoryWeight
#print axioms auxPackingToThreePartition
end Instance
end Unary
