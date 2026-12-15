import ExactGroups
namespace Unary

private theorem nonnegSum (t : List Int) (hp : ∀ x ∈ t, 0 < x) : 0 ≤ t.sum := by
  induction t with
  | nil => simp
  | cons x t ih =>
    have := hp x (by simp)
    have h := ih (fun y hy => hp y (by simp [hy]))
    rw [List.sum_cons];omega

private theorem bandGroup (t : List Int) (hp : ∀ x ∈ t, 0 < x) (j : Nat) :
    0 ≤ pref t j ∧ pref t j ≤ t.sum := by
  have h1 := nonnegSum (t.take j) (fun x hx => hp x (List.mem_of_mem_take hx))
  have h2 := nonnegSum (t.drop j) (fun x hx => hp x (List.mem_of_mem_drop hx))
  have hh := congrArg List.sum (List.take_append_drop j t)
  rw [cat] at hh
  unfold pref;omega

/-- Leave the last reset outside the signed core. -/
theorem assemble (B : Int) (ts : List (List Int)) (ht : groups B ts) (ne : ts ≠ []) :
    ∃ w, (w++[-B]).Perm (ts.flatten ++ List.replicate ts.length (-B)) ∧ Data.inBand B w := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨hs,hp⟩ := ht t (by simp)
    by_cases he : ts=[]
    · subst ts
      refine ⟨t,by simp,?_⟩
      intro j _
      rw [← hs]
      exact bandGroup t hp j
    obtain ⟨w,pw,hw⟩ := ih (fun x hx => ht x (by simp [hx])) he
    refine ⟨t ++ (-B)::w,?_,?_⟩
    · apply List.perm_iff_count.mpr
      intro x
      have c := pw.count_eq x
      rw [List.flatten_cons,List.length_cons,List.replicate_succ]
      simp only [List.count_append,List.count_cons] at c ⊢
      omega
    intro j hj
    by_cases le : j ≤ t.length
    · rw [pref,List.take_append_of_le_length le,← hs]
      exact bandGroup t hp j
    · rw [List.length_append,List.length_cons] at hj
      let k := j-t.length-1
      have eq : j=t.length+(k+1) := by unfold k;omega
      have h := hw k (by unfold k;omega)
      rw [pref,eq,List.take_append,List.take_succ_cons,cat,List.sum_cons]
      unfold pref at h;omega

theorem packingToRows (g : Data) (a : List Int) (s : Nat) (hp : 0<s)
    (core : g.core = a ++ List.replicate (s-1) (-g.b))
    (ts us : List (List Int)) (ht : groups g.b ts) (hu : groups g.b us)
    (nt : ts ≠ []) (nu : us ≠ [])
    (pn : ts.length+us.length=2*s)
    (balance : ts.flatten.length+ts.length = us.flatten.length+us.length)
    (hall : (ts.flatten++us.flatten).Perm (a++a)) :
    DoubledOrdering.orderable (g.walls++g.walls) := by
  obtain ⟨w,pw,hw⟩ := assemble _ ts ht nt
  obtain ⟨v,pv,hv⟩ := assemble _ us hu nu
  apply g.doubledSignedRows.mpr
  refine ⟨w,v,?_,?_,hw,hv⟩
  · apply List.perm_iff_count.mpr
    intro x
    have p1 := pw.count_eq x
    have p2 := pv.count_eq x
    have p3 := hall.count_eq x
    rw [core]
    simp only [List.count_append,List.count_replicate,List.count_cons,List.count_nil] at p1 p2 p3 ⊢
    split <;> rename_i h
    · simp only [if_pos h] at p1 p2; omega
    · simp only [if_neg h] at p1 p2; omega
  · have l1 := pw.length_eq
    have l2 := pv.length_eq
    simp only [List.length_append, List.length_cons,List.length_nil,List.length_replicate] at l1 l2
    omega

theorem groupSum (B : Int) (ts : List (List Int)) (h : groups B ts) :
    ts.flatten.sum = (ts.length:Int)*B := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h1 := (h t (by simp)).1
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [List.flatten_cons,cat,h1,h2,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega
#print axioms packingToRows
end Unary
