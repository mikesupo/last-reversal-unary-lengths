/-
S.A.I.L. | Michael S. Moniz | Unary constructions | December 2026
Proof development by ChatGPT. Lean 4.19.0, Std.
The source is a bounded running sum instance. The companion source lemma
identifies its special cases coming from 3-Partition.
-/
import CommonMiddle
import DoubledOrdering

namespace Unary
open PrefixArithmetic DoubledOrdering

def pref (a : List Int) (j : Nat) := (a.take j).sum
theorem cat (a b : List Int) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih]; omega
theorem psum {a b : List Int} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap a b t => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k
theorem rept (n : Nat) (x : Int) : (List.replicate n x).sum = n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.sum_cons,ih,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

theorem cntTake {α : Type} [BEq α] (l : List α) (x : α) (i : Nat) :
    (l.take i).count x ≤ l.count x := by
  have h := congrArg (List.count x) (List.take_append_drop i l)
  rw [List.count_append] at h
  omega

theorem liftPerm {α β : Type} [DecidableEq α] (f : α → β)
    {a : List α} {b : List β} (p : b.Perm (a.map f)) :
    ∃ t : List α, t.Perm a ∧ b = t.map f := by
  induction b generalizing a with
  | nil =>
    have h := p.length_eq
    simp at h
    have ha := List.length_eq_zero_iff.mp h.symm
    subst a
    exact ⟨[],.nil,rfl⟩
  | cons y b ih =>
    have hm : y ∈ a.map f := p.mem_iff.mp (by simp)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have he := List.perm_cons_erase hx
    have h : b.Perm ((a.erase x).map f) := (p.trans (he.map f)).cons_inv
    obtain ⟨t,ht,rfl⟩ := ih h
    exact ⟨x::t,(ht.cons x).trans he.symm,rfl⟩

structure Data where
  b : Int
  core : List Int
  hb : 0 < b
  hn : 3 ≤ core.length
  ht : core.sum = b
  range : ∀ x ∈ core, x = -b ∨ (0 < x ∧ x ≤ b)

namespace Data
variable (g : Data)
def n : Nat := g.core.length+1
def D : Int := 30*g.n
def H : Int := 10*g.n+2
def X : Int := g.D*g.b+g.H
def plain (z : Int) := g.X+g.D*z+3
def special (e : Int) := g.H+3-3*g.n+e
def work (e : Int) : List Int := (g.core.map g.plain)++[g.special e]
def flat := List.replicate g.n g.X
def free := g.flat++g.work 0
def walls := g.flat++g.work 1++[2,2]
def delta (w : List Int) (j : Nat) := pref w j - (j:Int)*g.X

/-- The signed list includes all ordinary resets. One final reset is reserved. -/
def pack : Prop := ∃ z : List Int, z.Perm g.core ∧
    ∀ j : Nat, j ≤ z.length → 0 ≤ pref z j ∧ pref z j ≤ g.b

theorem hn4 : 4 ≤ g.n := by unfold n; have := g.hn; omega
theorem dp : 0 < g.D := by unfold D; have := g.hn4; omega
theorem room : g.H+3*g.n+1 < g.D := by
  unfold D H; have := g.hn4; omega
theorem xp : g.H + g.D ≤ g.X := by
  have h := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ g.b by have := g.hb; omega)
    (show 0 ≤ g.D by have := g.dp; omega)
  rw [Int.mul_one] at h
  unfold X; omega
theorem big : 4 < g.X := by
  have := g.xp; have := g.dp; have := g.hn4; unfold H at *; omega
@[simp] theorem flen : g.flat.length = g.n := by simp [flat]
@[simp] theorem wlen (e : Int) : (g.work e).length = g.n := by simp [n,work]
@[simp] theorem fsum : g.flat.sum = (g.n:Int)*g.X := rept _ _
theorem fp (i : Nat) (hi : i ≤ g.n) : pref g.flat i = (i:Int)*g.X := by
  rw [pref,flat,List.take_replicate,Nat.min_eq_left hi,rept]
theorem plainSum (xs : List Int) :
    (xs.map g.plain).sum = (xs.length:Int)*g.X + g.D*xs.sum + 3*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
        Int.add_mul,Int.one_mul,List.sum_cons,Int.mul_add,ih,plain]
    omega
theorem wsum (e : Int) : (g.work e).sum = (g.n:Int)*g.X+e := by
  have hn : (g.n:Int) = g.core.length+1 := by simp [n]
  rw [work,cat,g.plainSum,g.ht,hn,Int.add_mul,Int.one_mul,
      List.sum_cons,List.sum_nil,special]
  have hx : g.X = g.D*g.b+g.H := rfl
  omega
theorem workBounds (e : Int) (he : e=0 ∨ e=1) (w : Int) (hw : w ∈ g.work e) :
    4 < w ∧ w ≤ 2*g.X ∧ w ≠ g.X := by
  have hr := g.room
  have hn := g.hn4
  have hx := g.xp
  have hd := g.dp
  have hk : g.H = 10*g.n+2 := rfl
  have hv : g.X = g.D*g.b+g.H := rfl
  simp only [work,List.mem_append,List.mem_singleton,List.mem_map] at hw
  rcases hw with ⟨x,hx',rfl⟩|rfl
  · unfold plain
    rcases g.range x hx' with h|h
    · rw [h,Int.mul_neg];omega
    · have hi := Int.mul_le_mul_of_nonneg_left h.2 (by omega : 0 ≤ g.D)
      have lo := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) (by omega : 0 ≤ g.D)
      rw [Int.mul_one] at lo
      omega
  · unfold special;omega

/-- A feasible source ordering gives all the strict proper prefix inequalities. -/
theorem headOrder (e : Int) (ok : g.pack) :
    ∃ w, w.Perm (g.work e) ∧ ∀ j : Nat, 0 < j → j < g.n →
      0 < g.delta w j ∧ g.delta w j < g.X := by
  obtain ⟨z,hz,h⟩ := ok
  refine ⟨z.map g.plain ++ [g.special e], (hz.map g.plain).append_right _, ?_⟩
  intro j hj hk
  have hz' := hz.length_eq
  have hm : j ≤ z.length := by unfold n at hk; omega
  have hh : j ≤ (z.map g.plain).length := by simpa
  obtain ⟨h1,h2⟩ := h j hm
  have dp := g.dp
  have hl := Int.mul_nonneg (show 0 ≤ g.D by omega) h1
  have hu := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ g.D by omega)
  unfold pref at hl hu
  rw [delta,pref,List.take_append_of_le_length hh,← List.map_take,g.plainSum,
      List.length_take,Nat.min_eq_left hm]
  unfold X H
  omega

/-- Removing an unknown order of numeric tags recovers bounded signed steps. -/
def decode : Option Int → Int
  | none => -g.b
  | some z => z
def stamp (e : Int) : Option Int → Int
  | none => g.special e
  | some z => g.plain z
def marks : List (Option Int) := (g.core.map some) ++ [none]

theorem marksStamp (e : Int) : g.marks.map (g.stamp e) = g.work e := by
  simp only [marks,work,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl
theorem marksDecode : g.marks.map g.decode = g.core ++ [-g.b] := by
  simp [marks,List.map_map,Function.comp_def,decode]
theorem stampSum (e : Int) (z : List (Option Int)) :
    (z.map (g.stamp e)).sum = (z.length:Int)*g.X + g.D*(z.map g.decode).sum +
      3*z.length + (e-3*g.n)*(z.count none:Int) := by
  induction z with
  | nil => simp
  | cons a z ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul,Int.mul_add, List.count_cons,ih]
    cases a with
    | none =>
      simp only [stamp,decode,special,Int.mul_neg,beq_self_eq_true,if_true,Int.ofNat_succ,Int.mul_add,Int.mul_one]
      have hx : g.X = g.D*g.b+g.H := rfl
      omega
    | some x =>
      simp only [stamp,decode,plain,reduceCtorEq,beq_iff_eq,if_false,Nat.add_zero]
      omega

theorem bounds (q r : Int) (h : -(3*(g.n:Int)+1) ≤ r ∧ r ≤ 3*g.n+1)
    (h1 : 0 ≤ g.D*q+r) (h2 : g.D*q+r < g.X) : 0 ≤ q ∧ q ≤ g.b := by
  have hm := g.room
  have hh : g.H = 10*g.n+2 := rfl
  have hd := g.dp
  unfold X at h2
  constructor
  · by_cases hq : 0 ≤ q
    · exact hq
    have hx := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (by omega : 0 ≤ g.D)
    rw [Int.mul_neg, Int.mul_one] at hx
    omega
  · by_cases hq : q ≤ g.b
    · exact hq
    have hx := Int.mul_le_mul_of_nonneg_left (by omega : g.b+1 ≤ q) (by omega : 0 ≤ g.D)
    rw [Int.mul_add, Int.mul_one] at hx
    omega

theorem decodeOrder (e : Int) (he : e=0 ∨ e=1) (w : List Int)
    (pw : w.Perm (g.work e))
    (hi : ∀ j : Nat, 0 < j → j < g.n → 0 ≤ g.delta w j ∧ g.delta w j < g.X) :
    g.pack := by
  rw [← g.marksStamp e] at pw
  obtain ⟨z,hz,rfl⟩ := liftPerm _ pw
  have hl : z.length = g.n := by rw [hz.length_eq]; simp [n,marks]
  have hp : (z.map g.decode).Perm (g.core ++ [-g.b]) := by
    rw [← g.marksDecode]
    exact hz.map _
  have hz1 : z.count none = 1 := by
    rw [List.count_eq_countP,hz.countP_eq,← List.count_eq_countP,marks,List.count_append]
    have hno : (g.core.map some).count none = 0 := List.count_eq_zero.mpr (by simp)
    simp [hno]
  have hb : ∀ j : Nat, j < g.n →
      0 ≤ pref (z.map g.decode) j ∧ pref (z.map g.decode) j ≤ g.b := by
    intro j hj
    by_cases hj0 : j=0
    · subst j; have := g.hb; simp [pref]; omega
    have hh := hi j (by omega) hj
    have hle : j ≤ z.length := by omega
    have hc := cntTake z none j
    have herr : -(3*(g.n:Int)+1) ≤ 3*j+(e-3*g.n)*((z.take j).count none:Int) ∧
        3*j+(e-3*g.n)*((z.take j).count none:Int) ≤ 3*g.n+1 := by
      have heq : (z.take j).count none=0 ∨ (z.take j).count none=1 := by omega
      rcases heq with h|h <;> rw [h] <;> simp only [Int.natCast_zero,Int.natCast_one,Int.mul_zero,Int.mul_one] <;> omega
    simp only [delta,pref, ← List.map_take, g.stampSum,List.length_take,Nat.min_eq_left hle] at hh
    rw [pref,← List.map_take]
    exact g.bounds _ _ herr (by omega) (by omega)
  generalize hraw : z.map g.decode = v at hp hb
  have hlen := hp.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  have hu : v ≠ [] := by intro heq; simp [heq] at hlen
  obtain ⟨y,u,hu'⟩ : ∃ y : List Int, ∃ u : Int, v = y++[u] := by
    have hr : v.reverse ≠ [] := by simpa using hu
    cases hrev : v.reverse with
    | nil => exact False.elim (hr hrev)
    | cons u us => exact ⟨us.reverse,u,by simpa using congrArg List.reverse hrev⟩
  clear hraw
  subst v
  have hy : y.length = g.core.length := by simpa using hlen
  have hyy := hb y.length (by unfold n;omega)
  rw [pref, List.take_left] at hyy
  have hsum := psum hp
  simp only [cat, List.sum_cons,List.sum_nil,g.ht] at hsum
  have hm : u ∈ g.core ++ [-g.b] := hp.mem_iff.mp (by simp)
  have hr : u = -g.b := by
    rcases List.mem_append.mp hm with h|h
    · have h1 := g.range u h;omega
    · simpa using h
  subst u
  refine ⟨y, (List.perm_append_right_iff _).mp hp, ?_⟩
  intro j hj
  have h := hb j (by unfold n;omega)
  simpa only [pref,List.take_append_of_le_length hj] using h

#print axioms headOrder
#print axioms decodeOrder

end Data
end Unary

