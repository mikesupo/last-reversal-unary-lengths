/-
S.A.I.L. | Michael S. Moniz | December 2026
Necessary count conditions for freely splitting a doubled wall encoding.
These lemmas concern selections and cuts, not the entire auxiliary construction.
-/
import ThreePartition
namespace Unary.Data
variable (g : Data)

theorem halfArithmetic (u d s e t : Int) (ht : t=0 ∨ t=1) (hd : -2 ≤ d ∧ d ≤ 2)
    (hs : -(g.n:Int) ≤ s ∧ s ≤ g.n) (he : -1 ≤ e ∧ e ≤ 1)
    (h : t = g.D*u + 3*s - 10*g.n*d + (1-3*g.n)*e) :
    d = 0 ∧ e = t ∧ ((t = 0 ∧ s = 0) ∨ (t = 1 ∧ s = g.n)) := by
  have hn := g.hn4
  have hδ : g.D = 30*g.n := rfl
  have bh : -20*(g.n:Int) ≤ 10*g.n*d ∧ 10*g.n*d ≤ 20*g.n := by
    have a := Int.mul_le_mul_of_nonneg_left hd.1 (by omega : (0:Int) ≤ 10*g.n)
    have b := Int.mul_le_mul_of_nonneg_left hd.2 (by omega : (0:Int) ≤ 10*g.n)
    omega
  have d1 : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  have hu := g.smallMultiple u (g.D*u) rfl
  have h0 : g.D*u=0 := by
    apply hu <;> rcases d1 with rfl|rfl|rfl <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] at h <;> omega
  have dz : d=0 := by
    by_cases hz : d=0
    · exact hz
    have hds : 10*(g.n:Int)*d ≤ -(10*g.n) ∨ 10*(g.n:Int) ≤ 10*g.n*d := by
      by_cases hpos : d<0
      · have a := Int.mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (by omega : (0:Int) ≤ 10*g.n)
        rw [Int.mul_neg,Int.mul_one] at a
        exact Or.inl a
      · have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (by omega : (0:Int) ≤ 10*g.n)
        rw [Int.mul_one] at a
        exact Or.inr a
    rcases d1 with rfl|rfl|rfl <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] at h <;> omega
  subst d
  rcases ht with rfl|rfl <;> rcases d1 with rfl|rfl|rfl <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] at h <;> omega

theorem halfSelection (l r : List Int) (p : (l++r).Perm (g.walls++g.walls))
    (hl : l.length=g.walls.length) (t : Int) (ht : t=0 ∨ t=1)
    (hsum : l.sum=g.walls.sum+t) :
    l.count 2 = 2 ∧ (l.count (g.special 1):Int) = 1+t ∧
      ((t=0 ∧ l.count g.X=g.n) ∨ (t=1 ∧ l.count g.X=0)) := by
  obtain ⟨hw,h2,hx,hf⟩ := g.totals 1 (.inr rfl) 2
  change g.walls.length = _ at hw
  change g.walls.count 2 = _ at h2
  change g.walls.count g.X = _ at hx
  change g.walls.count (g.special 1) = _ at hf
  have pairs (v : Int) : l.count v + r.count v = g.walls.count v + g.walls.count v := by
    simpa only [List.count_append] using p.count_eq v
  have c2 := pairs 2
  have cx := pairs g.X
  have cf := pairs (g.special 1)
  have hr := p.length_eq
  simp only [List.length_append] at hr
  have h1 := g.big
  have boundl := twoCounts l g.X 2 (by omega)
  have boundr := twoCounts r g.X 2 (by omega)
  have H (x : Int) (h : x ∈ g.walls) : x=g.X ∨ x=2 ∨ x ∈ g.work 1 := by
    simp only [walls,flat,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil] at h
    rcases h with (h|h)|h
    · exact .inl h.2
    · exact .inr (.inr h)
    · exact .inr (.inl (by simpa using h))
  obtain ⟨u,hu⟩ := g.countEq 1 (.inr rfl) l (by
    intro x hm
    have h := p.mem_iff.mp (List.mem_append.mpr (.inl hm))
    exact H x (by simpa using h))
  obtain ⟨v,hv⟩ := g.countEq 1 (.inr rfl) g.walls H
  have h := g.halfArithmetic (u-v) ((l.count 2:Int)-g.walls.count 2)
    (g.num l-g.num g.walls) ((l.count (g.special 1):Int)-g.walls.count (g.special 1)) t ht
    (by omega) (by unfold num;omega) (by omega)
    (by rw [hl] at hu; simp only [Int.mul_sub];omega)
  unfold num at h
  omega

/-- A cut at an even residual of one isolates all n flat entries on the first side. -/
theorem doubleUnitGap (a c : List Int)
    (p : (a++c).Perm (g.walls++g.walls))
    (ha : a.length=g.walls.length) (hc : c.length=g.walls.length)
    (hs : a.sum=c.sum) (j : Nat) (hj : j≤a.length)
    (gap : pref c j - pref a j = 1) :
    (a.take j).count g.X = g.n ∧ (c.take j).count g.X = 0 ∧
    (a.take j).count 2 = (c.take j).count 2 ∧ j = g.n + (a.take j).count 2 := by
  have h := psum p
  rw [cat,cat] at h
  obtain ⟨ha2,_,hax⟩ := g.halfSelection a c p ha 0 (.inl rfl) (by omega)
  have pp : ((c.take j ++ a.drop j) ++ (a.take j ++ c.drop j)).Perm
      (g.walls++g.walls) := by
    refine List.Perm.trans ?_ p
    apply List.perm_iff_count.mpr
    intro x
    have h1 := congrArg (List.count x) (List.take_append_drop j a)
    have h2 := congrArg (List.count x) (List.take_append_drop j c)
    simp only [List.count_append] at h1 h2 ⊢
    omega
  have hx := congrArg List.sum (List.take_append_drop j a)
  rw [cat] at hx
  unfold pref at gap
  obtain ⟨ht,_,hu⟩ := g.halfSelection _ _ pp
    (by rw [List.length_append,List.length_take,List.length_drop];omega)
    1 (.inr rfl) (by rw [cat];omega)
  have hw := g.wallLen
  have count (x : Int) := congrArg (List.count x) (List.take_append_drop j a)
  have h1 := count g.X
  have h2 := count 2
  have hl := twoCounts (a.take j) g.X 2 (by have := g.big;omega)
  have hr := twoCounts (a.drop j) g.X 2 (by have := g.big;omega)
  have h3 := twoCounts (c.take j) g.X 2 (by have := g.big;omega)
  have h4 := twoCounts (c.drop j) g.X 2 (by have := g.big;omega)
  have cutx := congrArg (List.count g.X) (List.take_append_drop j c)
  have cut2 := congrArg (List.count (2:Int)) (List.take_append_drop j c)
  have pc := (List.perm_append_comm (l₁:=c) (l₂:=a)).trans p
  obtain ⟨hc2,_,hcx⟩ := g.halfSelection c a pc hc 0 (.inl rfl) (by omega)
  simp only [List.count_append,List.length_take,List.length_drop] at h1 h2 ht hu hl hr h3 h4 cutx cut2
  omega

#print axioms halfSelection
#print axioms doubleUnitGap
end Unary.Data
