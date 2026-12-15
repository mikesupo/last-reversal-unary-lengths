/- S.A.I.L. | Michael S. Moniz | Unary v1.0, from draft 0.6.
   Written by Claude for the 0.5 review as Mine05.lean, split into two files by
   ChatGPT. The executable examples are now in RecordExamples.lean. -/
/- Claude's own checks on top of SourceCheck.lean and Endpoint.lean. Lean 4.19.0. -/
import SourceCheck
import Endpoint
namespace ClaudeFive
open Unary Unary.Source PrefixArithmetic DoubledOrdering

/-- Every rejected record gives the three fixed lists, whatever the reason for rejection. -/
theorem rejectedOut (v : Record) (h : ¬Valid v) :
    wall (some v) = [2,2] ∧ free (some v) = [5,5,5,5] ∧ doubled (some v) = [2,2,2,2] := by
  simp [wall,free,doubled,total,h]

theorem missingOut : wall none = [2,2] ∧ free none = [5,5,5,5] ∧ doubled none = [2,2,2,2] :=
  ⟨rfl,rfl,rfl⟩

/-- A rejected or missing record is a NO instance of the source side and of all three targets. -/
theorem rejectedNo (v : Option Record) (h : ∀ r, v = some r → ¬Valid r) :
    ¬yes v ∧ ¬attainable (wall v) ∧ ¬orderable (free v) ∧ ¬orderable (doubled v) := by
  have n : ¬yes v := by
    cases v with
    | none => simp [yes]
    | some r => simp [yes,h r rfl]
  exact ⟨n,fun a => n ((wallIff v).mpr a),fun a => n ((freeIff v).mpr a),
    fun a => n ((doubledIff v).mpr a)⟩

/-- Valid is exactly the five conditions carried by Unary.Instance. -/
theorem validOfInstance (u : Instance) : Valid ⟨u.items,u.b,u.m⟩ :=
  ⟨u.hb,u.hm,u.len,u.total,u.sizes⟩

/-- Control for Endpoint.lean: without divisibility the bound fails. Three copies of the
smallest entry 3 in a successful order. -/
theorem controlOrder : orderable [3,4,3,5,3] :=
  ⟨[3,4,3,5,3],List.Perm.refl _,by simp [accepts]⟩
theorem controlCount : ([3,4,3,5,3] : List Int).count 3 = 3 := by decide

/-- The bound 2 is attained, and doubling such a list is blocked. -/
theorem tight : orderable [2,4,2] := ⟨[2,4,2],List.Perm.refl _,by simp [accepts]⟩
theorem tightBlocked : ¬orderable ([2,4,2]++[2,4,2]) :=
  doubleBlocked (d := 2) (by decide) _ (by decide) (by decide)

/-- The numerical restrictions of Theorem 1 and of page 5 on EVERY input, rejected ones included
(the counterpart of Source.doubledShape for the other two maps). -/
theorem wallShape (v : Option Record) :
    (wall v).count 2 = 2 ∧ ∀ w ∈ wall v, w = 2 ∨ 4 < w := by
  have bad : ([2,2] : List Int).count 2 = 2 ∧ ∀ w ∈ ([2,2] : List Int), w = 2 ∨ 4 < w :=
    ⟨by decide,fun w hw => .inl (by simpa using hw)⟩
  cases v with
  | none => exact bad
  | some r =>
    by_cases h : Valid r
    · simp only [wall,total,dif_pos h]
      exact ⟨(ofValid r h).sizesExact.2.2.1,
        fun w hw => ((ofValid r h).sizesPositive.2 w hw).imp_right And.left⟩
    · simp [wall,total,h]

theorem freeShape (v : Option Record) : ∀ w ∈ free v, 4 < w := by
  have bad : ∀ w ∈ ([5,5,5,5] : List Int), 4 < w := by decide
  cases v with
  | none => exact bad
  | some r =>
    by_cases h : Valid r
    · simp only [free,total,dif_pos h]
      exact fun w hw => ((ofValid r h).sizesPositive.1 w hw).1
    · simp [free,total,h]

#print axioms rejectedOut
#print axioms missingOut
#print axioms rejectedNo
#print axioms validOfInstance
#print axioms controlOrder
#print axioms controlCount
#print axioms tight
#print axioms tightBlocked
#print axioms wallShape
#print axioms freeShape
end ClaudeFive
