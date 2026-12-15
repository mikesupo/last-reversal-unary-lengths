/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
Complete discrete equivalence for the doubled construction on pages 8–10.
Inputs are promise instances of 3-Partition.
-/
import AuxPad
namespace Unary.Instance
open DoubledOrdering
variable (u : Instance)

def rowData : Data := u.padded.aux u.paddedEven
def doubledOutput := u.rowData.walls ++ u.rowData.walls

theorem strongDoubled :
    threePartition u.items u.b ↔ orderable u.doubledOutput :=
  u.padEvenIff.trans (u.padded.evenIff u.paddedEven)

theorem scalePadded :
    u.m ≤ u.padded.m ∧ u.padded.m ≤ u.m+1 ∧ u.padded.b ≤ 30*u.b := by
  have h := u.hb
  unfold padded
  split
  · omega
  · simp [plusOne]

theorem doubledSize :
    u.doubledOutput.length = 106*u.padded.m + 4 ∧
    u.doubledOutput.count 2 = 4 ∧
    u.doubledOutput.sum = 4*((u.rowData.n:Int)*u.rowData.X)+10 := by
  have n : 2*u.rowData.n = 53*u.padded.m := u.padded.auxN u.paddedEven
  have s : u.rowData.walls.sum = 2*((u.rowData.n:Int)*u.rowData.X)+5 := by
    rw [Data.walls,cat,cat,Data.fsum,Data.wsum,List.sum_cons,List.sum_cons,List.sum_nil]
    omega
  rw [doubledOutput,List.length_append,List.count_append,cat,s,Data.wallLen,Data.wallTwos]
  omega

theorem doubledShape :
    (∀ x, u.doubledOutput.count x % 2 = 0) ∧
    (∀ x ∈ u.doubledOutput, x = 2 ∨ 4 < x ∧ x ≤ 2*u.rowData.X) := by
  have hx := u.rowData.big
  constructor
  · intro x;rw [doubledOutput,List.count_append];omega
  · intro x hm
    have h : x ∈ u.rowData.walls := by simpa [doubledOutput] using hm
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · have eq := (List.mem_replicate.mp h).2;omega
      · have := u.rowData.workBounds 1 (.inr rfl) x h;omega
    · left;simpa using h

#print axioms strongDoubled
#print axioms doubledSize
#print axioms doubledShape
end Unary.Instance
