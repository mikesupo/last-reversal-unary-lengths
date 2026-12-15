/-
S.A.I.L. | Michael S. Moniz | Unary 02 follow-up
The two row count equations are hypotheses. This file is a small integer lemma.
It does not formalize the reduction or the existence of a successful ordering.
-/
import Std
namespace Unary02

/-- The full doubled packing contains 12m triples and m quadruples.
    The two rows have equal length, charging one reset per group. -/
theorem unequalCountsRequireEight (m t₁ t₂ q₁ q₂ : Nat)
    (even : m % 2 = 0)
    (triples : t₁ + t₂ = 12*m) (quads : q₁ + q₂ = m)
    (equalLength : 4*t₁ + 5*q₁ = 4*t₂ + 5*q₂)
    (unequal : t₁ + q₁ ≠ t₂ + q₂) : 8 ≤ m := by
  omega

/-- At m = 8, these row counts give 212 signed steps on each side. -/
theorem eightCounts :
    (53 + 43 = 12*8) ∧ (0 + 8 = 8) ∧
    (4*53 + 5*0 = 212) ∧ (4*43 + 5*8 = 212) ∧
    (53 + 0 = 53) ∧ (43 + 8 = 51) ∧ (4*212 + 4 = 852) := by
  decide

#print axioms unequalCountsRequireEight
#print axioms eightCounts
end Unary02
