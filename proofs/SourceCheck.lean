/-
S.A.I.L. | Michael S. Moniz | Unary 0.5 | Lean 4.19.0 with Std
Total maps on parsed records, including the parse-failure value none.
No assumption about the complexity of parsing or executing these maps.
Claude's Unary 04 check for four 2s is generalized below to any common
value. Formal development and integration by ChatGPT.
-/
import AuxSize
namespace Unary.Source
open PrefixArithmetic DoubledOrdering

structure Record where
  items : List Int
  b : Int
  m : Nat

def Valid (v : Record) : Prop :=
  0 < v.b ∧ 0 < v.m ∧ v.items.length = 3*v.m ∧ v.items.sum = v.m*v.b ∧
  ∀ x ∈ v.items, v.b < 4*x ∧ 2*x < v.b

instance (v : Record) : Decidable (Valid v) := by unfold Valid;infer_instance

def ofValid (v : Record) (h : Valid v) : Instance :=
  ⟨v.items,v.b,v.m,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

/-- none represents a failure to parse a record. -/
def yes : Option Record → Prop
  | none => False
  | some v => Valid v ∧ threePartition v.items v.b

def total (f : Instance → List Int) (reject : List Int) : Option Record → List Int
  | none => reject
  | some v => if h : Valid v then f (ofValid v h) else reject

def wall := total (fun u => u.encode.walls) [2,2]
def free := total (fun u => u.encode.free) [5,5,5,5]
def doubled := total Instance.doubledOutput [2,2,2,2]

private theorem pairSame (x : Int) (a : List Int) (p : a.Perm [x,x]) : a = [x,x] := by
  have hm : ∀ y ∈ a, y = x := fun y hy => by simpa using p.mem_iff.mp hy
  match a,p.length_eq with
  | [y,z],_ => rw [hm y (by simp),hm z (by simp)]

theorem twoReject : ¬ attainable [2,2] := by
  rintro ⟨a,c,p,q,h⟩
  rw [pairSame _ _ p,pairSame _ _ q] at h
  have := h 1 (by decide) (by decide)
  simp at this

theorem fourReject (x : Int) : ¬ orderable [x,x,x,x] := by
  rintro ⟨w,p,h⟩
  have hm : ∀ y ∈ w, y=x := fun y hy => by simpa using p.mem_iff.mp hy
  match w, p.length_eq, h with
  | [a,b,c,d], _, h =>
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    subst a
    subst b
    simp [accepts] at h

private theorem extend (f : Instance → List Int) (bad : List Int) (P : List Int → Prop)
    (fail : ¬ P bad)
    (pass : ∀ u : Instance, threePartition u.items u.b ↔ P (f u))
    (v : Option Record) : yes v ↔ P (total f bad v) := by
  cases v with
  | none => simp [yes,total,fail]
  | some v =>
    by_cases h : Valid v
    · simp only [yes,h,true_and,total,dif_pos]
      exact pass (ofValid v h)
    · simp [yes,total,h,fail]

theorem wallIff (v : Option Record) : yes v ↔ attainable (wall v) :=
  extend _ _ _ twoReject Instance.strongWall v

theorem freeIff (v : Option Record) : yes v ↔ orderable (free v) :=
  extend _ _ _ (fourReject 5) Instance.strongAlternating v

theorem doubledIff (v : Option Record) : yes v ↔ orderable (doubled v) :=
  extend _ _ _ (fourReject 2) Instance.strongDoubled v

def shape (xs : List Int) : Prop :=
  xs.count 2 = 4 ∧ (∀ x, xs.count x % 2 = 0) ∧ ∀ x ∈ xs, x = 2 ∨ 4 < x

private theorem badShape : shape [2,2,2,2] := by
  refine ⟨by decide,?_,?_⟩
  · intro x
    by_cases h : x=2
    · subst x;decide
    · simp [List.count_cons,Ne.symm h,h]
  · intro x hx
    exact .inl (by simpa using hx)

theorem doubledShape (v : Option Record) : shape (doubled v) := by
  cases v with
  | none => exact badShape
  | some v =>
    by_cases h : Valid v
    · simp only [doubled,total,dif_pos h]
      let u := ofValid v h
      refine ⟨u.doubledSize.2.1,u.doubledShape.1,?_⟩
      intro x hx
      exact (u.doubledShape.2 x hx).imp_right And.left
    · simpa [doubled,total,h] using badShape

#print axioms twoReject
#print axioms fourReject
#print axioms wallIff
#print axioms freeIff
#print axioms doubledIff
#print axioms doubledShape
end Unary.Source
