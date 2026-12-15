/-
S.A.I.L. • Michael S. Moniz • 14 December 2026
Originally a supplement to fixed-length reversals v0.2. Formalization by ChatGPT.
Use Lean 4.19.0 with the unchanged Interlacing.lean from v0.2.
The recurrence below imposes no constraint on odd and even multisets.
-/
import Interlacing

namespace DoubledOrdering
open PrefixArithmetic

/-- Process the next entry by r' = x - r. Every nonfinal r' is positive.
    At exhaustion the residual must equal zero. -/
def accepts : Int → List Int → Prop
  | r, [] => r = 0
  | r, x::xs => (xs ≠ [] → 0 < x-r) ∧ accepts (x-r) xs

/-- Just one permutation of the input is required. -/
def orderable (M : List Int) : Prop :=
  ∃ w : List Int, w.Perm M ∧ accepts 0 w

private theorem permSum {A B : List Int} (h : A.Perm B) : A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sumApp (A B : List Int) : (A++B).sum = A.sum+B.sum := by
  induction A with
  | nil => simp
  | cons x A ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih]; omega

/-- Starting after some pairs with residual g, take entries alternately from A and B. -/
private theorem weave (A B : List Int) (g : Int)
    (hl : A.length = B.length) (hs : A.sum = g+B.sum)
    (bounds : ∀ j : Nat, j < A.length →
      (j = 0 ∨ (A.take j).sum < g + (B.take j).sum) ∧
      g + (B.take j).sum < (A.take (j+1)).sum) :
    ∃ w : List Int, w.Perm (A++B) ∧ accepts g w := by
  induction A generalizing B g with
  | nil =>
    cases B with
    | nil => exact ⟨[], List.Perm.refl _, by simpa [accepts] using hs.symm⟩
    | cons b B => simp at hl
  | cons a A ih =>
    cases B with
    | nil => simp at hl
    | cons b B =>
      have len : A.length = B.length := by simpa using hl
      let r := b - (a-g)
      have sum : A.sum = r+B.sum := by
        rw [List.sum_cons, List.sum_cons] at hs
        unfold r
        omega
      have pos : 0 < a-g := by
        have h := (bounds 0 (by simp)).2
        simp at h
        omega
      have sub : ∀ j : Nat, j < A.length →
          (j = 0 ∨ (A.take j).sum < r + (B.take j).sum) ∧
          r + (B.take j).sum < (A.take (j+1)).sum := by
        intro j hj
        have h := bounds (j+1) (by simp [hj])
        simp only [List.take_succ_cons, List.sum_cons] at h
        unfold r
        omega
      obtain ⟨w, hw, ha⟩ := ih B r len sum sub
      have rp : w ≠ [] → 0 < r := by
        intro hn
        have hlw := hw.length_eq
        rw [List.length_append] at hlw
        have hp : 0 < w.length := List.length_pos_iff.mpr hn
        have h := (bounds 1 (by rw [List.length_cons]; omega)).1
        simp at h
        unfold r
        omega
      refine ⟨a::b::w, ?_, ?_⟩
      · exact List.Perm.cons a ((hw.cons b).trans List.perm_middle.symm)
      · exact ⟨fun _ => pos, rp, ha⟩

theorem doubleForward (L : List Int) (hL : ∀ x ∈ L, 0 < x)
    (h : attainable L) : orderable (L++L) := by
  obtain ⟨A,B,hA,hB,hi⟩ := h
  have hl := hA.length_eq.trans hB.length_eq.symm
  have hs : A.sum = 0+B.sum := by
    rw [Int.zero_add, permSum hA, permSum hB]
  have b : ∀ j : Nat, j < A.length →
      (j = 0 ∨ (A.take j).sum < 0 + (B.take j).sum) ∧
      0 + (B.take j).sum < (A.take (j+1)).sum := by
    intro j hj
    rw [Int.zero_add]
    by_cases hz : j = 0
    · subst j
      refine ⟨Or.inl rfl, ?_⟩
      cases A with
      | nil => simp at hj
      | cons a A =>
        have hp := hL a (hA.mem_iff.mp (by simp))
        simpa using hp
    · have hi' := hi j (by omega) hj
      exact ⟨Or.inr hi'.1, hi'.2⟩
  obtain ⟨w,hw,ha⟩ := weave A B 0 hl hs b
  exact ⟨w, hw.trans (hA.append hB), ha⟩

/-- Twice a realizable subset sum exceeds the whole sum by d. -/
def excess (w : List Int) (d : Int) : Prop :=
  ∃ t : Int, subsetTotal w t ∧ 2*t = w.sum + d

private theorem includeEntry {w : List Int} {d : Int} (x : Int) (h : excess w d) :
    excess (x::w) (d+x) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t+x, Or.inr ?_, ?_⟩
  · rwa [show t+x-x=t by omega]
  · rw [List.sum_cons]; omega

private theorem skipEntry {w : List Int} {d : Int} (x : Int) (h : excess w d) :
    excess (x::w) (d-x) := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t, Or.inl ht, by rw [List.sum_cons]; omega⟩

def both (w : List Int) (r extra : Int) : Prop :=
  excess w (extra+r) ∧ excess w (extra-r)

private theorem liftBoth {w : List Int} {r extra : Int} (x : Int)
    (h : both w (x-r) extra) : both (x::w) r extra := by
  constructor
  · rw [show extra+r=extra-(x-r)+x by omega]
    exact includeEntry x h.2
  · rw [show extra-r=extra+(x-r)-x by omega]
    exact skipEntry x h.1

private theorem ordinaryBoth {w : List Int} {r : Int} (h : accepts r w) :
    both w r 0 := by
  induction w generalizing r with
  | nil =>
    rw [accepts] at h
    subst r
    simp [both,excess,subsetTotal]
  | cons x xs ih => exact liftBoth x (ih h.2)

/-- A positive incoming residual and at least two remaining 2s ensure
    that one of the 2s is internal. Its two incident residuals must be 1.
    Including it in both subset constructions raises both excesses by 2. -/
private theorem internalTwo (w : List Int) (r : Int) (h : accepts r w)
    (hr : 0 < r) (hc : 2 ≤ w.count 2) : both w r 2 := by
  induction w generalizing r with
  | nil => simp at hc
  | cons x xs ih =>
    have hn : xs ≠ [] := by
      intro he
      subst xs
      have hl := List.count_le_length (a:=(2:Int)) (l:=[x])
      simp only [List.length_cons,List.length_nil] at hl
      omega
    have hp := h.1 hn
    by_cases hx : x = 2
    · subst x
      have hh : r = 1 := by omega
      subst r
      have hp' := ordinaryBoth h.2
      constructor
      · rw [show (2:Int)+1=0+(2-1)+2 by decide]
        exact includeEntry 2 hp'.1
      · rw [show (2:Int)-1=0-(2-1)+2 by decide]
        exact includeEntry 2 hp'.2
    · have hc' : 2 ≤ xs.count 2 := by
        simpa [List.count_cons,hx,Ne.symm hx] using hc
      exact liftBoth x (ih _ h.2 hp hc')

/-- Even two endpoints cannot absorb three copies of 2. -/
theorem halfPlusOne (w : List Int) (h : accepts 0 w) (hc : 3 ≤ w.count 2) :
    excess w 2 := by
  cases w with
  | nil => simp at hc
  | cons x xs =>
    have ht : 2 ≤ xs.count 2 := by
      rw [List.count_cons] at hc
      split at hc <;> omega
    have hn : xs ≠ [] := by intro he; subst xs; simp at ht
    have hb := internalTwo xs _ h.2 (h.1 hn) ht
    have hx : both (x::xs) 0 2 := liftBoth x hb
    simpa using hx.1

private theorem splitTotal (A B : List Int) (t : Int) (h : subsetTotal (A++B) t) :
    ∃ u v : Int, subsetTotal A u ∧ subsetTotal B v ∧ t = u+v := by
  induction A generalizing t with
  | nil => exact ⟨0,t,rfl,h,by omega⟩
  | cons a A ih =>
    rw [List.cons_append,subsetTotal] at h
    rcases h with h|h
    · obtain ⟨u,v,hu,hv,he⟩ := ih _ h
      exact ⟨u,v,Or.inl hu,hv,he⟩
    · obtain ⟨u,v,hu,hv,he⟩ := ih _ h
      exact ⟨u+a,v,Or.inr (by rwa [show u+a-a=u by omega]),hv,by omega⟩

private theorem complementTotal (L : List Int) (t : Int) (h : subsetTotal L t) :
    subsetTotal L (L.sum - t) := by
  induction L generalizing t with
  | nil => simp [subsetTotal] at *; assumption
  | cons a L ih =>
    rcases h with h|h
    · right
      rw [List.sum_cons,show a+L.sum-t-a=L.sum-t by omega]
      exact ih _ h
    · left
      rw [List.sum_cons,show a+L.sum-t=L.sum-(t-a) by omega]
      exact ih _ h

theorem doubleReverse (L : List Int) (hc : 2 ≤ L.count 2)
    (h : orderable (L++L)) : adjacentTotals L := by
  obtain ⟨w, hw, ha⟩ := h
  have hc' : 3 ≤ w.count 2 := by
    rw [hw.count_eq, List.count_append]
    omega
  obtain ⟨t, ht, he⟩ := halfPlusOne w ha hc'
  rw [permSum hw, sumApp] at he
  obtain ⟨u,v,hu,hv,hv'⟩ := splitTotal L L t (transport hw t ht)
  exact ⟨L.sum-v, u, complementTotal _ _ hv,hu,by omega⟩

/-- Reduction for an unrestricted single ordering of the doubled instance.
    There is no constraint on the quantities assigned to odd positions. -/
theorem doubledReduction (xs : List Int) (t : Int) (ne : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) :
    subsetTotal xs t ↔ orderable (encode xs t ++ encode xs t) := by
  obtain ⟨rest,eq,_,hw⟩ := shape xs t ne hx ht
  have hc : 2 ≤ (encode xs t).count 2 := by
    rw [eq]
    simp [List.count_cons]
  have hp : ∀ x ∈ encode xs t, 0 < x := by
    rw [eq]
    intro x h
    simp only [List.mem_cons] at h
    rcases h with h|h|h
    · omega
    · omega
    · have hs := hw x h; omega
  exact ⟨fun h => doubleForward _ hp (forwardReduction xs t hx ht h),
         fun h => recover xs t hx ht (doubleReverse _ hc h)⟩

/-- This equivalence is asserted only on the image of the encoding. -/
theorem encodedEquivalence (xs : List Int) (t : Int) (ne : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) :
    attainable (encode xs t) ↔ orderable (encode xs t ++ encode xs t) :=
  (reduction xs t hx ht).symm.trans (doubledReduction xs t ne hx ht)

/-- The single list has 6n+4 entries. Every multiplicity is even. -/
theorem doubledShape (xs : List Int) (t : Int) (ne : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) :
    let M := encode xs t ++ encode xs t
    M.length = 6*xs.length+4 ∧ M.count 2 = 4 ∧
    (∀ z : Int, ∃ m : Nat, M.count z = 2*m) ∧
    ∀ w ∈ M, w = 2 ∨ (4 < w ∧ w < 20*(scale xs t*4^xs.length)) := by
  obtain ⟨rest,eq,hl,hw⟩ := shape xs t ne hx ht
  have hc : rest.count 2 = 0 := by
    apply Classical.byContradiction
    intro h
    have hm := List.count_pos_iff.mp (show 0 < rest.count 2 by omega)
    have hh := hw 2 hm
    omega
  dsimp only
  rw [eq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.length_append]
    simp only [List.length_cons]
    omega
  · rw [List.count_append]
    simp [List.count_cons,hc]
  · intro z
    rw [List.count_append]
    exact ⟨(2::2::rest).count z,by omega⟩
  · intro w hm
    simp only [List.mem_append, or_self, List.mem_cons] at hm
    rcases hm with he|he|he
    · exact Or.inl he
    · exact Or.inl he
    · exact Or.inr (hw _ he)

#print axioms doubledShape
#print axioms doubleForward
#print axioms halfPlusOne
#print axioms doubleReverse
#print axioms doubledReduction
#print axioms encodedEquivalence

end DoubledOrdering

