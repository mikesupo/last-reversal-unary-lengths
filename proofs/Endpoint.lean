/-
Michael S. Moniz | S.A.I.L. | Unary 0.5 | Lean 4.19.0 with Std
He (2026), §1, recalls Rempe's endpoint observation for the value one.
The elementary argument here also works in any positive integer unit.
Formalization by ChatGPT.
-/
import DoubledOrdering
namespace DoubledOrdering

private theorem multipleLower {d r : Int} (hd : 0 < d) (hr : 0 < r)
    (h : d ∣ r) : d ≤ r := by
  obtain ⟨t,rfl⟩ := h
  by_cases ht : 1 ≤ t
  · have := Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt hd)
    simpa using this
  · have := Int.mul_le_mul_of_nonneg_left (show t ≤ 0 by omega) (Int.le_of_lt hd)
    simp at this
    omega

private theorem afterFirst {d : Int} (hd : 0 < d) (w : List Int) (r : Int)
    (hr : 0 < r) (dr : d ∣ r) (all : ∀ x ∈ w, d ∣ x)
    (h : accepts r w) : w.count d ≤ 1 := by
  induction w generalizing r with
  | nil => simp
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      rw [List.count_cons,List.count_nil]
      split <;> decide
    rw [accepts] at h
    have pos := h.1 he
    have ge := multipleLower hd hr dr
    have ne : x ≠ d := by omega
    have div := Int.dvd_sub (all x (by simp)) dr
    rw [List.count_cons,if_neg (by simpa using ne),Nat.add_zero]
    exact ih _ pos div (fun y hy => all y (List.mem_cons_of_mem x hy)) h.2

/-- If all entries are multiples of d, only the two endpoints can have value d. -/
theorem endpointBound {d : Int} (hd : 0 < d) (L : List Int)
    (all : ∀ x ∈ L, d ∣ x) (ok : orderable L) : L.count d ≤ 2 := by
  obtain ⟨w,p,h⟩ := ok
  rw [← p.count_eq d]
  cases w with
  | nil => simp
  | cons x xs =>
    by_cases he : xs = []
    · subst xs
      rw [List.count_cons,List.count_nil]
      split <;> decide
    rw [accepts] at h
    have div := all x (p.mem_iff.mp (by simp))
    have bound := afterFirst hd xs (x-0) (h.1 he) (by simpa using div)
      (fun y hy => all y (p.mem_iff.mp (List.mem_cons_of_mem x hy))) h.2
    rw [List.count_cons]
    split <;> omega

theorem doubleBlocked {d : Int} (hd : 0 < d) (L : List Int)
    (all : ∀ x ∈ L, d ∣ x) (two : 2 ≤ L.count d) : ¬orderable (L++L) := by
  intro h
  have a : ∀ x ∈ L++L, d ∣ x := by
    intro x hx
    exact all x (by simpa using hx)
  have := endpointBound hd _ a h
  rw [List.count_append] at this
  omega

#print axioms endpointBound
#print axioms doubleBlocked
end DoubledOrdering
