import AuxTags
namespace Unary.Instance
inductive Item where
  | U (x : Int)
  | C (i : Nat) (s : Bool)
  | V (i : Nat) (s : Bool)
  deriving DecidableEq
open Item
variable (u : Instance)
def good : Item → Prop
  | U x => u.legal x
  | C i _ | V i _ => i < u.r
def lead : Item → Int
  | U _ => 4
  | C _ _ => 6
  | V _ _ => 5
def code : Item → Int
  | U _ => 0
  | C i s => 2 * u.tag i s
  | V i s => -u.tag i s
def low : Item → Int
  | U x => 8*x
  | C i _ => 4*(u.b-u.z i)
  | V i _ => 2*(u.b+u.z i)
def val (a : Item) : Int := u.M * lead a + u.J * u.code a + u.low a
def site (i : Nat) := [U (u.z i),C i true,C i false,V i true,V i false]
def allItems := u.idx.flatMap u.site
def A := u.allItems.map u.val

theorem allGood (a : Item) (ha : a ∈ u.allItems) : u.good a := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
  have h1 := List.mem_range.mp hi
  simp only [site,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact u.zlegal _ h1
  all_goals exact h1

theorem leadRange (a : Item) : lead a=4 ∨ lead a=5 ∨ lead a=6 := by
  cases a <;> simp [lead]
theorem codeBound (a : Item) (ha : u.good a) :
    -(2*u.top) ≤ u.code a ∧ u.code a ≤ 2*u.top := by
  have := u.d3p;have := u.d2p;have := u.topPos
  cases a with
  | U x => simp only [code];omega
  | C i s | V i s =>
    have h := u.fb i ha
    cases s <;> simp [code,tag] <;> omega
theorem lowBound (a : Item) (ha : u.good a) :
    0 ≤ u.low a ∧ u.low a ≤ 4*u.b := by
  have hb := u.hb
  cases a with
  | U x => simp only [good,legal,low] at ha ⊢;omega
  | C i s | V i s =>
    have h := u.zlegal i ha
    unfold legal at h
    simp only [low];omega
theorem itemBounds (a : Item) (ha : u.good a) :
    7*u.M ≤ 2*u.val a ∧ u.val a ≤ 7*u.M ∧ 0 < u.val a ∧ u.val a ≤ u.B := by
  have := u.scaleM
  have hJ := u.jpos
  have hb := u.hb
  have j : u.J=100*(u.b+1) := rfl
  have m : u.M=100*(u.J*u.top) := rfl
  have lo := u.lowBound a ha
  have t := u.codeBound a ha
  have x := Int.mul_le_mul_of_nonneg_left t.1 (show 0≤u.J by omega)
  have y := Int.mul_le_mul_of_nonneg_left t.2 (show 0≤u.J by omega)
  rw [Int.mul_neg,Int.mul_comm 2 u.top,← Int.mul_assoc] at x
  rw [Int.mul_comm 2 u.top,← Int.mul_assoc] at y
  unfold val B
  rcases leadRange a with h|h|h <;> rw [h] <;> omega

theorem itemRange (x : Int) (hx : x ∈ u.A) : 0 < x ∧ x ≤ u.B := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (u.itemBounds a (u.allGood a ha)).2.2

theorem sumField (v : Item → Int) (l h : Int) (w : List Item)
    (ok : ∀ a ∈ w, u.good a) (hv : ∀ a, u.good a → l ≤ v a ∧ v a ≤ h) :
    (w.length:Int)*l ≤ (w.map v).sum ∧ (w.map v).sum ≤ (w.length:Int)*h := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have head := hv x (ok x (by simp))
    have tail := ih (fun a ha => ok a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul]
    omega

private theorem nsizes (w : List Item) (ok : ∀ a ∈ w, u.good a)
    (h : (w.map u.val).sum = u.B) :
    w.length=3 ∨ w.length=4 := by
  have hM := u.scaleM
  have hj : u.J = 100*(u.b+1) := rfl
  have hb := u.hb
  have tp := u.sumField (fun a => 2*u.val a) (7*u.M) (14*u.M) w ok (by
    intro a ha;have := u.itemBounds a ha;dsimp only;omega)
  have dbl : ∀ vs : List Item, (vs.map (fun a => 2*u.val a)).sum = 2*(vs.map u.val).sum := by
    intro vs;induction vs with
    | nil => simp
    | cons x v ih => simp only [List.map_cons,List.sum_cons,ih];omega
  rw [dbl,h,B] at tp
  by_cases lo : w.length < 3
  · have bad := Int.mul_le_mul_of_nonneg_right (show (w.length:Int)≤2 by omega)
      (show 0≤14*u.M by omega)
    omega
  by_cases hi : 4 < w.length
  · have bad := Int.mul_le_mul_of_nonneg_right (show (5:Int)≤w.length by omega)
      (show 0≤7*u.M by omega)
    omega
  omega

theorem parts (w : List Item) : (w.map u.val).sum =
    u.M*(w.map lead).sum + u.J*(w.map u.code).sum + (w.map u.low).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add,val];omega

private theorem separated (d x t : Int) (hd : 0<d) (lo : -d<t) (hi : t<d)
    (eq : d*x+t=0) : x=0 := by
  by_cases h : x<0
  · have ht := Int.mul_le_mul_of_nonneg_left (show x≤-1 by omega) (show 0≤d by omega)
    rw [Int.mul_neg,Int.mul_one] at ht;omega
  by_cases h' : 0<x
  · have ht := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega) (show 0≤d by omega)
    rw [Int.mul_one] at ht;omega
  omega

/-- Numeric exactness implies both tag equalities and the residual equality. -/
theorem fields (w : List Item) (ok : ∀ a ∈ w, u.good a)
    (h : (w.map u.val).sum = u.B) :
    (w.length=3 ∨ w.length=4) ∧ (w.map lead).sum=16 ∧
    (w.map u.code).sum=0 ∧ (w.map u.low).sum=8*u.b := by
  have len := u.nsizes w ok h
  have hb := u.hb
  have hm := u.scaleM
  have j : u.J=100*(u.b+1) := rfl
  have m : u.M=100*(u.J*u.top) := rfl
  have hlow := u.sumField u.low 0 (4*u.b) w ok u.lowBound
  have hcode := u.sumField u.code (-(2*u.top)) (2*u.top) w ok u.codeBound
  have bs : 0 ≤ (w.map u.low).sum ∧ (w.map u.low).sum ≤ 16*u.b ∧
      -(8*u.top) ≤ (w.map u.code).sum ∧ (w.map u.code).sum ≤ 8*u.top := by
    have := u.topPos
    have he : (w.length:Int)=3 ∨ (w.length:Int)=4 := by omega
    rcases he with e|e <;> rw [e] at hlow hcode <;> omega
  have neg := Int.mul_le_mul_of_nonneg_left bs.2.2.1 (show 0 ≤ u.J by omega)
  have pos := Int.mul_le_mul_of_nonneg_left bs.2.2.2 (show 0 ≤ u.J by omega)
  rw [Int.mul_neg,Int.mul_comm 8 u.top,← Int.mul_assoc] at neg
  rw [Int.mul_comm 8 u.top,← Int.mul_assoc] at pos
  rw [u.parts,B] at h
  have big := separated u.M ((w.map lead).sum-16)
    (u.J*(w.map u.code).sum+(w.map u.low).sum-8*u.b)
    (by omega) (by omega) (by omega) (by rw [Int.mul_sub];omega)
  have leadEq : (w.map lead).sum = 16 := by omega
  rw [leadEq] at h
  have small := separated u.J (w.map u.code).sum ((w.map u.low).sum-8*u.b)
    (by omega) (by omega) (by omega) (by omega)
  rw [small,Int.mul_zero] at h
  exact ⟨len,leadEq,small,by omega⟩

#print axioms fields
end Unary.Instance
