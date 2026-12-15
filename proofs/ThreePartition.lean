/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
3-Partition to the wall and unrestricted ordering predicates.
Formalization by ChatGPT. The complexity and cost arguments are in the note.
-/
import UnaryAlternating
namespace Unary
open PrefixArithmetic DoubledOrdering

/-- A list split into consecutive triples whose entries sum to b. -/
def triples (b : Int) : List Int → Prop
  | [] => True
  | x::y::z::zs => x+y+z=b ∧ triples b zs
  | _ => False

def threePartition (xs : List Int) (b : Int) : Prop :=
  ∃ w : List Int, w.Perm xs ∧ triples b w

def band (b : Int) (w : List Int) : Prop :=
  ∀ j : Nat, 0 ≤ pref w j ∧ pref w j ≤ b

theorem packBand (g : Data) : g.pack ↔
    ∃ w : List Int, w.Perm (g.core++[-g.b]) ∧ band g.b w := by
  constructor
  · rintro ⟨t,ht,hb⟩
    refine ⟨t++[-g.b],ht.append_right _,?_⟩
    intro j
    by_cases hj : j≤t.length
    · simpa only [pref,List.take_append_of_le_length hj] using hb j hj
    · have hl : (t++[-g.b]).length ≤ j := by simp;omega
      have hh := g.hb
      rw [pref,List.take_of_length_le hl,cat,psum ht,g.ht,List.sum_cons,List.sum_nil]
      omega
  · rintro ⟨w,hw,hb⟩
    have hn : w ≠ [] := by
      have hh := hw.length_eq
      intro he;subst w;simp at hh
    obtain ⟨y,u,hu'⟩ : ∃ y : List Int, ∃ u : Int, w = y++[u] := by
      have hr : w.reverse ≠ [] := by simpa using hn
      cases hrev : w.reverse with
      | nil => exact False.elim (hr hrev)
      | cons u us => exact ⟨us.reverse,u,by simpa using congrArg List.reverse hrev⟩
    subst w
    have hyy := hb y.length
    rw [pref,List.take_left] at hyy
    have hsum := psum hw
    simp only [cat, List.sum_cons,List.sum_nil,g.ht] at hsum
    have hm : u ∈ g.core ++ [-g.b] := hw.mem_iff.mp (by simp)
    have hr : u = -g.b := by
      rcases List.mem_append.mp hm with h|h
      · have h1 := g.range u h;omega
      · simpa using h
    subst u
    refine ⟨y, (List.perm_append_right_iff _).mp hw, ?_⟩
    intro j hj
    simpa only [pref,List.take_append_of_le_length hj] using hb j

theorem toBand (b : Int) (hb : 0 < b) (m : Nat) (xs : List Int)
    (hl : xs.length=3*m) (hx : ∀ x ∈ xs, b<4*x ∧ 2*x<b)
    (h : triples b xs) :
    ∃ w : List Int, w.Perm (xs++List.replicate m (-b)) ∧ band b w := by
  induction m generalizing xs with
  | zero =>
    simp at hl;subst xs
    exact ⟨[],.nil,by intro j;simp [pref];omega⟩
  | succ m ih =>
    obtain ⟨x,y,z,t,rfl⟩ : ∃ x y z : Int, ∃ t : List Int, xs=x::y::z::t := by
      cases xs with
      | nil => simp at hl;omega
      | cons x xs =>
        cases xs with
        | nil => simp at hl;omega
        | cons y xs =>
          cases xs with
          | nil => simp at hl;omega
          | cons z t => exact ⟨x,y,z,t,rfl⟩
    have h1 := hx x (by simp)
    have h2 := hx y (by simp)
    have h3 := hx z (by simp)
    rw [triples] at h
    obtain ⟨w,pw,ok⟩ := ih t (by simp only [List.length_cons] at hl;omega)
      (fun d hd => hx d (by simp [hd])) h.2
    refine ⟨x::y::z::(-b)::w,?_,?_⟩
    · rw [List.replicate_succ]
      exact List.Perm.cons x (List.Perm.cons y (List.Perm.cons z
        ((pw.cons (-b)).trans List.perm_middle.symm)))
    intro j
    match j with
    | 0 => simp [pref];omega
    | 1 => simp [pref];omega
    | 2 => simp [pref];omega
    | 3 => simp [pref];omega
    | j+4 =>
      have hh := ok j
      simp only [pref,List.take_succ_cons,List.sum_cons] at hh ⊢
      omega

def positive (x : Int) : Bool := decide (0 < x)
theorem fromBand (b : Int) (hb : 0 < b) (m : Nat) (w : List Int)
    (hl : w.length=4*m) (hx : ∀ x ∈ w, x = -b ∨ b<4*x ∧ 2*x<b)
    (h : band b w) : triples b (w.filter positive) := by
  induction m generalizing w with
  | zero => simp at hl;subst w; simp [triples]
  | succ m ih =>
    obtain ⟨x,y,z,d,t,rfl⟩ : ∃ x y z d : Int, ∃ t : List Int, w=x::y::z::d::t := by
      cases w with
      | nil => simp at hl;omega
      | cons x w =>
        cases w with
        | nil => simp at hl;omega
        | cons y w =>
          cases w with
          | nil => simp at hl;omega
          | cons z w =>
            cases w with
            | nil => simp at hl;omega
            | cons d t => exact ⟨x,y,z,d,t,rfl⟩
    have x0 := hx x (by simp)
    have y0 := hx y (by simp)
    have z0 := hx z (by simp)
    have d0 := hx d (by simp)
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [pref] at h1 h2 h3 h4
    have hp : 0 < x ∧ 0 < y ∧ 0 < z ∧ d = -b ∧ x+y+z=b := by omega
    have hd : ¬0<d := by omega
    simp only [List.filter_cons,positive,decide_eq_true_eq, if_pos hp.1,if_pos hp.2.1,
      if_pos hp.2.2.1,if_neg hd,triples]
    refine ⟨hp.2.2.2.2,ih t (by simp only [List.length_cons] at hl;omega)
      (fun v hv => hx v (by simp [hv])) ?_⟩
    intro j
    have hh := h (j+4)
    simp only [pref,List.take_succ_cons,List.sum_cons] at hh ⊢
    omega

/-- Ordinary promise for the strongly NP-complete 3-Partition problem. -/
structure Instance where
  items : List Int
  b : Int
  m : Nat
  hb : 0 < b
  hm : 0 < m
  len : items.length = 3*m
  total : items.sum = m*b
  sizes : ∀ x ∈ items, b < 4*x ∧ 2*x < b

namespace Instance
variable (u : Instance)

def encode : Data where
  b := u.b
  core := u.items ++ List.replicate (u.m-1) (-u.b)
  hb := u.hb
  hn := by rw [List.length_append,u.len];have := u.hm;omega
  ht := by
    have h : ((u.m-1:Nat):Int) = (u.m:Int)-1 := by have := u.hm;omega
    rw [cat,u.total,rept,h,Int.mul_neg,Int.sub_mul,Int.one_mul]
    omega
  range := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · have := u.sizes x h; have := u.hb;right;omega
    · exact Or.inl (List.mem_replicate.mp h).2

theorem scale : u.encode.n = 4*u.m := by
  simp only [Data.n,encode,List.length_append,List.length_replicate,u.len]
  have := u.hm;omega

theorem itemsIff : threePartition u.items u.b ↔ u.encode.pack := by
  have he : u.encode.core++[-u.encode.b] = u.items++List.replicate u.m (-u.b) := by
    change (u.items++List.replicate (u.m-1) (-u.b))++[-u.b]=_
    rw [List.append_assoc,← List.replicate_succ',Nat.sub_add_cancel u.hm]
  rw [packBand,he]
  constructor
  · rintro ⟨v,p,h⟩
    obtain ⟨w,pw,hw⟩ := toBand u.b u.hb u.m v (p.length_eq.trans u.len)
      (fun t ht => u.sizes t (p.mem_iff.mp ht)) h
    exact ⟨w, pw.trans (p.append_right _), hw⟩
  · rintro ⟨v,p,h⟩
    have hi : u.items.filter positive = u.items := List.filter_eq_self.mpr (by
      intro x hx
      have := u.sizes x hx
      have := u.hb
      simp only [positive,decide_eq_true_eq];omega)
    refine ⟨v.filter positive,?_,fromBand u.b u.hb u.m v ?_ ?_ h⟩
    · have hh := p.filter positive
      rw [List.filter_append,hi,List.filter_replicate,if_neg (by
        have := u.hb
        simp only [positive,decide_eq_true_eq];omega),List.append_nil] at hh
      exact hh
    · rw [p.length_eq,List.length_append,u.len,List.length_replicate];omega
    · intro x hx
      rcases List.mem_append.mp (p.mem_iff.mp hx) with hx|hx
      · exact Or.inr (u.sizes x hx)
      · exact Or.inl (List.mem_replicate.mp hx).2

/-- Two independent permutations of the SAME list. -/
theorem strongWall :
    threePartition u.items u.b ↔ attainable u.encode.walls :=
  u.itemsIff.trans u.encode.wallReduction

/-- ONE unrestricted order of the unary list. No prescribed parity classes. -/
theorem strongAlternating :
    threePartition u.items u.b ↔ orderable u.encode.free :=
  u.itemsIff.trans u.encode.freeReduction

/-- Exact lengths of the unary outputs, omitting delimiters. -/
theorem sizesExact :
    u.encode.free.length = 8*u.m ∧
    u.encode.walls.length = 8*u.m+2 ∧
    u.encode.walls.count 2 = 2 ∧
    u.encode.free.sum = 2*((u.encode.n:Int)*u.encode.X) ∧
    u.encode.walls.sum = 2*((u.encode.n:Int)*u.encode.X)+5 := by
  have h1 : u.encode.free.length = u.encode.n+u.encode.n := by
    rw [Data.free,List.length_append,Data.flen,Data.wlen]
  refine ⟨by have := u.scale;omega, by rw [Data.wallLen,u.scale];omega,
      u.encode.wallTwos,?_,?_⟩
  · rw [Data.free,cat,Data.fsum,Data.wsum];omega
  · rw [Data.walls,cat,cat,Data.fsum,Data.wsum,List.sum_cons,List.sum_cons,List.sum_nil];omega

theorem sizesPositive :
    (∀ w ∈ u.encode.free, 4 < w ∧ w ≤ 2*u.encode.X) ∧
    (∀ w ∈ u.encode.walls, w = 2 ∨ (4 < w ∧ w ≤ 2*u.encode.X)) := by
  have := u.encode.big
  constructor
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · have eq := (List.mem_replicate.mp h).2;omega
    · have := u.encode.workBounds 0 (.inl rfl) w h;omega
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · rcases List.mem_append.mp h with h|h
      · have eq := (List.mem_replicate.mp h).2;omega
      · have := u.encode.workBounds 1 (.inr rfl) w h;omega
    · left;simpa using h

#print axioms itemsIff
#print axioms strongWall
#print axioms strongAlternating
#print axioms sizesExact
#print axioms sizesPositive

end Instance

end Unary

