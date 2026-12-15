import Packing
namespace Unary
open PrefixArithmetic DoubledOrdering

theorem twoCounts (l : List Int) (x y : Int) (h : x ≠ y) :
    l.count x + l.count y ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split <;> split <;> omega

namespace Data
variable (g : Data)
def full (e : Int) (m : Nat) : List Int :=
    g.flat ++ g.work e ++ List.replicate m 2

def num (l : List Int) : Int := (l.length:Int) - l.count g.X - l.count 2

theorem ordinaryHigh (z : Int) (hz : z ∈ g.core) : g.H+3 ≤ g.plain z := by
  have hr : -g.b ≤ z := by have := g.range z hz; have := g.hb; omega
  have hm := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ g.D by have := g.dp;omega)
  rw [Int.mul_neg] at hm
  unfold plain X
  omega

theorem srange (e : Int) (he : e=0 ∨ e=1) :
    4 < g.special e ∧ g.special e < g.H+3 ∧ g.special e < g.X := by
  have hx := g.xp; have := g.hn4; have := g.room
  unfold special H at *
  omega

theorem totals (e : Int) (he : e=0 ∨ e=1) (m : Nat) :
    (g.full e m).length = 2*g.n+m ∧ (g.full e m).count 2 = m ∧
    (g.full e m).count g.X = g.n ∧ (g.full e m).count (g.special e) = 1 := by
  have bg := g.big
  have sp := g.srange e he
  have h1 : (g.work e).count 2=0 := List.count_eq_zero.mpr (by
    intro h; have := g.workBounds e he _ h; omega)
  have h2 : (g.work e).count g.X=0 := List.count_eq_zero.mpr (by
    intro h; have := g.workBounds e he _ h; omega)
  have h3 : (g.work e).count (g.special e)=1 := by
    have hz : (g.core.map g.plain).count (g.special e)=0 := List.count_eq_zero.mpr (by
      intro h
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
      have := g.ordinaryHigh z hz; omega)
    rw [work,List.count_append,hz];simp
  simp only [full,List.length_append, flen,wlen,List.length_replicate,List.count_append,h1,h2,h3,
    flat,List.count_replicate,beq_iff_eq]
  simp only [if_true, if_neg (show g.X ≠ 2 by omega), if_neg (show (2:Int) ≠ g.X by omega),
    if_neg (show g.X ≠ g.special e by omega),if_neg (show (2:Int) ≠ g.special e by omega)]
  simp <;> omega

theorem countEq (e : Int) (he : e=0 ∨ e=1) (l : List Int)
    (h : ∀ x ∈ l, x=g.X ∨ x=2 ∨ x ∈ g.work e) :
    ∃ u : Int, l.sum - (l.length:Int)*g.X =
       g.D*u + 3*g.num l - (10*(g.n:Int))*(l.count 2:Int) +
       (e-3*(g.n:Int))*(l.count (g.special e):Int) := by
  have bg := g.big
  have sp := g.srange e he
  have hk : g.H = 10*g.n+2 := rfl
  have hv : g.X = g.D*g.b+g.H := rfl
  induction l with
  | nil => exact ⟨0, by simp [num]⟩
  | cons x l ih =>
    obtain ⟨v,hh⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold num at hh ⊢
    simp only [List.sum_cons,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
        List.count_cons,beq_iff_eq]
    rcases h x (by simp) with hx|hx|hx
    · subst x
      refine ⟨v,?_⟩
      simp only [if_true, if_neg (show g.X ≠ 2 by omega),
          if_neg (show g.X ≠ g.special e by omega), Nat.add_zero,Int.ofNat_succ]
      omega
    · subst x
      refine ⟨v-g.b,?_⟩
      simp only [if_true, if_neg (show (2:Int) ≠ g.X by omega),
          if_neg (show (2:Int) ≠ g.special e by omega), Nat.add_zero, Int.ofNat_succ,
          Int.mul_add,Int.mul_one, Int.mul_sub g.D]
      omega
    · have hb := g.workBounds e he x hx
      simp only [if_neg hb.2.2, if_neg (show x ≠ 2 by omega), Nat.add_zero]
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨z,hz,eq⟩ := List.mem_map.mp hx
        have hp := g.ordinaryHigh z hz
        refine ⟨v+z,?_⟩
        rw [if_neg (by omega : x ≠ g.special e), Nat.add_zero,Int.mul_add g.D]
        unfold plain at eq
        omega
      · have hx' : x = g.special e := by simpa using hx
        refine ⟨v-g.b,?_⟩
        simp only [if_pos hx',Int.ofNat_succ, Int.mul_add,Int.mul_one, Int.mul_sub g.D]
        unfold special at hx'
        omega

theorem measured (e : Int) (he : e=0 ∨ e=1) (m : Nat) (l r : List Int)
    (p : (l++r).Perm (g.full e m)) :
    0 ≤ g.num l ∧ g.num l ≤ g.n ∧ l.count 2 ≤ m ∧
    ∃ (u f : Int), (f=0 ∨ f=1) ∧ l.sum - (l.length:Int)*g.X =
     g.D*u + 3*g.num l - (10*(g.n:Int))*(l.count 2:Int) + (e-3*(g.n:Int))*f := by
  obtain ⟨hl,h2,hx,hs⟩ := g.totals e he m
  rw [← p.length_eq,List.length_append] at hl
  rw [← p.count_eq,List.count_append] at h2 hx hs
  have bg := g.big
  have h1 := twoCounts l g.X 2 (by omega)
  have h3 := twoCounts r g.X 2 (by omega)
  obtain ⟨u,hu⟩ := g.countEq e he l (by
    intro x h
    have hm := p.mem_iff.mp (List.mem_append.mpr (.inl h))
    simp only [full,flat,List.mem_append,List.mem_replicate] at hm
    rcases hm with (h|h)|h
    · exact .inl h.2
    · exact .inr (.inr h)
    · exact .inr (.inl h.2))
  refine ⟨?_,?_,by omega,u,_,?_,hu⟩
  · unfold num;omega
  · unfold num;omega
  · omega

theorem smallMultiple (u t : Int) (h : g.D*u=t)
    (hlo : -g.D<t) (hhi : t<g.D) : t=0 := by
  have hdp := g.dp
  by_cases h0 : u=0
  · rw [h0,Int.mul_zero] at h;omega
  by_cases hp : 0 < u
  · have he := Int.mul_le_mul_of_nonneg_left (show 1≤u by omega) (by omega : 0≤g.D)
    rw [Int.mul_one] at he;omega
  · have he := Int.mul_le_mul_of_nonneg_left (show u≤-1 by omega) (by omega : 0≤g.D)
    rw [Int.mul_neg,Int.mul_one] at he;omega

theorem unitArithmetic (u d s e : Int) (hd : -2 ≤ d ∧ d ≤ 2)
    (hs : -(g.n:Int) ≤ s ∧ s ≤ g.n) (he : -1 ≤ e ∧ e ≤ 1)
    (h : 1 = g.D*u + 3*s - 10*g.n*d + (1-3*g.n)*e) :
    d = 0 ∧ e = 1 ∧ s = g.n := by
  have hn := g.hn4
  have hδ : g.D = 30*g.n := rfl
  have t : -20*(g.n:Int) ≤ 10*g.n*d ∧ 10*g.n*d ≤ 20*g.n := by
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
  rcases d1 with rfl|rfl|rfl <;> simp only [Int.mul_neg,Int.mul_one,Int.mul_zero] at h <;> omega

theorem unitLock (a c : List Int) (ha : a.Perm g.walls) (hc : c.Perm g.walls)
    (j : Nat) (hj : j ≤ a.length) (h : pref c j - pref a j = 1) :
    (a.take j).count g.X = g.n ∧ (c.take j).count g.X = 0 ∧
    (a.take j).count 2 = (c.take j).count 2 ∧ j = g.n + (a.take j).count 2 := by
  have pa : (a.take j ++ a.drop j).Perm (g.full 1 2) := by rw [List.take_append_drop]; exact ha
  have pc : (c.take j ++ c.drop j).Perm (g.full 1 2) := by rw [List.take_append_drop]; exact hc
  obtain ⟨a1,a2,a3,u,f,hf,ea⟩ := g.measured 1 (.inr rfl) _ _ _ pa
  obtain ⟨c1,c2,c3,v,k,hk,ec⟩ := g.measured 1 (.inr rfl) _ _ _ pc
  have ha' : (a.take j).length = j := by rw [List.length_take,Nat.min_eq_left hj]
  have hc' : (c.take j).length = j := by
    have hh := ha.length_eq.trans hc.length_eq.symm
    rw [List.length_take,Nat.min_eq_left (by omega)]
  rw [ha'] at ea
  rw [hc'] at ec
  unfold pref at h
  have g0 := g.unitArithmetic (v-u) (((c.take j).count 2:Int)-(a.take j).count 2)
    (g.num (c.take j)-g.num (a.take j)) (k-f)
    (by omega) (by omega) (by omega) (by simp only [Int.mul_sub];omega)
  obtain ⟨_,_,hx,_⟩ := g.totals 1 (.inr rfl) 2
  rw [← pa.count_eq,List.count_append] at hx
  unfold num at *
  omega

theorem parityLock (a c : List Int) (hp : (a++c).Perm g.free)
    (hl : a.length=c.length) (hs : a.sum=c.sum) :
    (a = g.flat ∧ c.Perm (g.work 0)) ∨ (c = g.flat ∧ a.Perm (g.work 0)) := by
  have p : (a++c).Perm (g.full 0 0) := by simpa [full,free] using hp
  obtain ⟨h1,h2,h3,u,e,he,eq⟩ := g.measured 0 (.inl rfl) _ _ _ p
  have h := hp.length_eq
  simp only [free,List.length_append,flen,wlen] at h
  have ha : a.length = g.n := by omega
  have hsum := psum hp
  rw [free,cat,cat,fsum,wsum] at hsum
  rw [ha,show a.count 2 = 0 by omega,Int.natCast_zero,Int.mul_zero] at eq
  have hδ : g.D = 30*g.n := rfl
  have hn := g.hn4
  have h0 : g.D*u=0 := by
    apply g.smallMultiple u _ rfl <;>
      rcases he with rfl|rfl <;> simp only [Int.mul_one,Int.mul_zero] at eq <;> omega
  have hc := (g.totals 0 (.inl rfl) 0).2.2.1
  rw [← p.count_eq,List.count_append] at hc
  unfold num at *
  unfold free at hp
  rcases he with rfl|rfl
  · rw [Int.mul_zero] at eq
    have hm : a=g.flat := by
      have ha1 : a.count g.X = a.length := by omega
      have hv := List.eq_replicate_of_mem (l:=a) (a:=g.X) (fun x hx =>
        (List.count_eq_length.mp ha1 x hx).symm)
      rw [ha] at hv; exact hv
    rw [hm] at hp
    exact .inl ⟨hm,(List.perm_append_left_iff _).mp hp⟩
  · rw [Int.mul_one] at eq
    have hm : c=g.flat := by
      have hc1 : c.count g.X = c.length := by omega
      have hv := List.eq_replicate_of_mem (l:=c) (a:=g.X) (fun x hx =>
        (List.count_eq_length.mp hc1 x hx).symm)
      rw [← hl,ha] at hv; exact hv
    rw [hm] at hp
    exact .inr ⟨hm,(List.perm_append_left_iff _).mp (List.perm_append_comm.trans hp)⟩
#print axioms unitLock
#print axioms parityLock

end Data
end Unary

