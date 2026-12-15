import AuxBuild
namespace Unary.Instance
variable (u : Instance)

private theorem quadGroups (m : Nat) (v : List Int)
    (hv : triples u.b v) (hl : v.length=3*m) (pos : ∀ x ∈ v, 0 < x) :
    ∃ qs : List (List Int), qs.length=m ∧ groups u.B qs ∧
      (∀ t ∈ qs, t.length=4) ∧ qs.flatten.Perm ((v ++ List.replicate m 0).map u.uv) := by
  induction m generalizing v with
  | zero =>
    simp at hl;subst v
    exact ⟨[],rfl,by simp [groups],by simp,by simp⟩
  | succ m ih =>
    match v with
    | [] | [_] | [_,_] => simp at hl <;> omega
    | x::y::z::vs =>
      rw [triples] at hv
      obtain ⟨qs,ls,gs,ks,ps⟩ := ih vs hv.2 (by simp only [List.length_cons] at hl; omega)
        (fun a ha => pos a (by simp [ha]))
      let g := [u.uv x,u.uv y,u.uv z,u.uv 0]
      have sum : g.sum=u.B := by
        simp only [g,List.sum_cons,List.sum_nil,u.us,B]
        omega
      have ok : ∀ a ∈ g, 0<a := by
        have := u.scaleM
        have := u.jpos
        have hx := pos x (by simp)
        have hy := pos y (by simp)
        have hz := pos z (by simp)
        intro a ha
        simp [g,u.us] at ha
        omega
      refine ⟨g::qs,by simp [ls],?_,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ⟨sum,ok⟩
        · exact gs _ ht
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · rfl
        · exact ks _ ht
      · rw [List.replicate_succ]
        simp only [g,List.flatten_cons,List.cons_append,List.nil_append,List.map_cons]
        apply List.Perm.cons
        apply List.Perm.cons
        apply List.Perm.cons
        rw [List.map_append,List.map_cons]
        rw [List.map_append] at ps
        exact (ps.cons _).trans List.perm_middle.symm

def fullSolution : Prop :=
  ∃ qs : List (List Int), qs.length=u.m ∧ groups u.B qs ∧
    (∀ t ∈ qs, t.length=4) ∧
    (u.fixedGroups.flatten ++ qs.flatten).Perm (u.A++u.A)

theorem allGroups (h : threePartition u.items u.b) : u.fullSolution := by
  obtain ⟨w,p,ok⟩ := h
  have hw (x : Int) (hx : x ∈ w) : 0<x := by
    have := u.sizes x (p.mem_iff.mp hx)
    have := u.hb;omega
  obtain ⟨qs,ls,gs,ks,ps⟩ := u.quadGroups u.m w ok (p.length_eq.trans u.len) hw
  have eq : qs.flatten.Perm u.remaining :=
    ps.trans ((p.append_right (List.replicate u.m 0)).map u.uv)
  exact ⟨qs,ls,gs,ks,(eq.append_left _).trans u.splitInventory⟩

/-- Both implications at the level of numerical packings, even before parity padding. -/
theorem auxPackingIff : HasExactPacking (u.A++u.A) u.B ↔ threePartition u.items u.b := by
  refine ⟨u.auxPackingToThreePartition, ?_⟩
  intro h
  obtain ⟨qs,_,gs,_,p⟩ := u.allGroups h
  refine ⟨u.fixedGroups++qs,?_,groupsAppend u.fixedOK.1 gs⟩
  rw [List.flatten_append];exact p

private theorem uniformFlatten (ts : List (List Int)) (k : Nat)
    (h : ∀ t ∈ ts, t.length=k) : ts.flatten.length=k*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hh := ih (fun y hy => h y (by simp [hy]))
    rw [List.flatten_cons,List.length_append,h t (by simp),hh,List.length_cons,Nat.mul_succ]
    omega

/-- A balanced decomposition of the constructed groups. -/
theorem evenSplit (he : u.m%2=0) (hp : u.fullSolution) :
    ∃ ts us : List (List Int), groups u.B ts ∧ groups u.B us ∧
      ts.length=13*u.m/2 ∧ us.length=13*u.m/2 ∧
      ts.flatten.length=20*u.m ∧ us.flatten.length=20*u.m ∧
      (ts.flatten++us.flatten).Perm (u.A++u.A) := by
  obtain ⟨qs,lq,gq,kq,p⟩ := hp
  let f := u.fixedGroups
  let fa := f.take (6*u.m)
  let fb := f.drop (6*u.m)
  let qa := qs.take (u.m/2)
  let qb := qs.drop (u.m/2)
  have lf : f.length=12*u.m := u.fixedLen
  have la : fa.length=6*u.m := by rw [show fa=f.take (6*u.m) from rfl,List.length_take];omega
  have lb : fb.length=6*u.m := by unfold fb;rw [List.length_drop];omega
  have ma : qa.length=u.m/2 := by unfold qa;rw [List.length_take];omega
  have mb : qb.length=u.m/2 := by unfold qb;rw [List.length_drop];omega
  have l1 := uniformFlatten fa 3 (fun t ht => u.fixedOK.2 t (List.mem_of_mem_take ht))
  have l2 := uniformFlatten fb 3 (fun t ht => u.fixedOK.2 t (List.mem_of_mem_drop ht))
  have l3 := uniformFlatten qa 4 (fun t ht => kq t (List.mem_of_mem_take ht))
  have l4 := uniformFlatten qb 4 (fun t ht => kq t (List.mem_of_mem_drop ht))
  refine ⟨fa++qa,fb++qb,?_,?_,?_,?_,?_,?_,?_⟩
  · exact groupsAppend (fun t ht => u.fixedOK.1 t (List.mem_of_mem_take ht))
      (fun t ht => gq t (List.mem_of_mem_take ht))
  · exact groupsAppend (fun t ht => u.fixedOK.1 t (List.mem_of_mem_drop ht))
      (fun t ht => gq t (List.mem_of_mem_drop ht))
  · rw [List.length_append];omega
  · rw [List.length_append];omega
  · rw [List.flatten_append,List.length_append];omega
  · rw [List.flatten_append,List.length_append];omega
  · have a : fa.flatten++fb.flatten=f.flatten := by
      rw [← List.flatten_append];unfold fa fb;rw [List.take_append_drop]
    have b : qa.flatten++qb.flatten=qs.flatten := by
      rw [← List.flatten_append];unfold qa qb;rw [List.take_append_drop]
    refine List.Perm.trans ?_ p
    rw [List.flatten_append,List.flatten_append,← b]
    change _root_.List.Perm _ (f.flatten ++ _)
    rw [← a]
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append];omega
#print axioms auxPackingIff
#print axioms evenSplit
end Unary.Instance
