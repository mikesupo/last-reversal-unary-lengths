/-
S.A.I.L. | Michael S. Moniz | Unary 0.6
Corollary of the common-middle construction and the endpoint lemma.
Developed by ChatGPT following Claude's divisibility example. Lean 4.19.0.
-/
import CommonMiddle
import Endpoint

namespace Unary
open PrefixArithmetic DoubledOrdering

/-- Increasing one occurrence of a repeated value by a positive gap
smaller than every entry of the remaining list gives both witnesses. -/
theorem gapWitness (a g : Int) (Z : List Int)
    (ha : 0 < a) (hg : 0 < g) (hz : ∀ z ∈ Z, g < z) :
    let L := a :: (a+g) :: Z
    attainable L ∧ orderable (L ++ L) := by
  let L := a :: (a+g) :: Z
  have h : attainable L := by
    refine universalZBypass L [a] [a+g] Z (List.Perm.refl _) ?_ ?_
    · simp only [validPrefix]
      omega
    · intro z hmem
      have := hz z hmem
      simp only [List.sum_cons,List.sum_nil]
      omega
  refine ⟨h, doubleForward L ?_ h⟩
  intro x hx
  simp only [L,List.mem_cons] at hx
  rcases hx with h1|h2|h3
  · omega
  · omega
  · have := hz x h3
    omega

/-- Let L(0) begin with two equal entries. Suppose all entries are positive
multiples of d and at least two equal d. For 0 ≤ g < d, increasing one of the
initial entries by g gives YES in either problem exactly when g is positive. -/
theorem gapCriterion (d a g : Int) (Z : List Int)
    (hd : 0 < d) (ha : 0 < a) (hz : ∀ z ∈ Z, 0 < z)
    (hall : ∀ z ∈ a :: a :: Z, d ∣ z) (hc : 2 ≤ (a :: a :: Z).count d)
    (h0 : 0 ≤ g) (h1 : g < d) :
    let L := a :: (a+g) :: Z
    (attainable L ↔ 0 < g) ∧ (orderable (L ++ L) ↔ 0 < g) := by
  by_cases he : g = 0
  · subst g
    have neg := doubleBlocked hd _ hall hc
    have pos : ∀ x ∈ a :: a :: Z, 0 < x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h|h|h
      · exact h.symm ▸ ha
      · exact h.symm ▸ ha
      · exact hz x h
    have no : ¬attainable (a :: a :: Z) := fun h => neg (doubleForward _ pos h)
    simp only [Int.add_zero]
    exact ⟨⟨fun h => (no h).elim, fun h => (by omega)⟩,
      ⟨fun h => (neg h).elim, fun h => (by omega)⟩⟩
  · have hp : 0 < g := by omega
    have hz' : ∀ z ∈ Z, g < z := by
      intro z hmem
      have mul := hall z (by simp [hmem])
      have bound : d ≤ z := Int.le_of_dvd (hz z hmem) mul
      omega
    have both := gapWitness a g Z ha hp hz'
    exact ⟨⟨fun _ => hp, fun _ => both.1⟩, ⟨fun _ => hp, fun _ => both.2⟩⟩

/-- With two occurrences of d retained in Z, both endpoints of the
closed interval fail. Every strictly intermediate integer gap succeeds. -/
theorem closedGapCriterion (d a g : Int) (Z : List Int)
    (hd : 0 < d) (ha : 0 < a) (hz : ∀ z ∈ Z, 0 < z)
    (haD : d ∣ a) (hzD : ∀ z ∈ Z, d ∣ z) (hc : 2 ≤ Z.count d)
    (h0 : 0 ≤ g) (h1 : g ≤ d) :
    let L := a :: (a+g) :: Z
    (attainable L ↔ 0 < g ∧ g < d) ∧ (orderable (L ++ L) ↔ 0 < g ∧ g < d) := by
  have cnt (x : Int) : 2 ≤ (a :: x :: Z).count d := by
    simp only [List.count_cons]
    split <;> split <;> omega
  have multiples (x : Int) (hx : d ∣ x) : ∀ z ∈ a :: x :: Z, d ∣ z := by
    intro z h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact haD
    · exact hx
    · exact hzD z h
  by_cases ht : g < d
  · simpa only [ht, and_true] using
      (gapCriterion d a g Z hd ha hz (multiples a haD) (cnt a) h0 ht)
  · have he : g = d := by omega
    subst g
    have neg := doubleBlocked hd _ (multiples (a+d) (Int.dvd_add haD (Int.dvd_refl d))) (cnt (a+d))
    have pos : ∀ x ∈ a :: (a+d) :: Z, 0 < x := by
      intro x h
      simp only [List.mem_cons] at h
      rcases h with h|h|h
      · omega
      · omega
      · exact hz x h
    have no : ¬attainable (a :: (a+d) :: Z) := fun h => neg (doubleForward _ pos h)
    exact ⟨⟨fun h => (no h).elim, fun h => (by omega)⟩,
      ⟨fun h => (neg h).elim, fun h => (by omega)⟩⟩

#print axioms closedGapCriterion
#print axioms gapWitness
#print axioms gapCriterion
end Unary
