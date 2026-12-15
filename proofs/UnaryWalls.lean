import Counting
namespace Unary
open PrefixArithmetic DoubledOrdering

/-- Reverse the prefix interval for an order of the work entries. -/
theorem Data.turn (g : Data) (e : Int) (he : e=0 ∨ e=1) (w : List Int)
    (pw : w.Perm (g.work e))
    (hi : ∀ j : Nat, 0 < j → j < g.n → e-g.X < g.delta w j ∧ g.delta w j ≤ e) :
    g.pack := by
  have hl := pw.length_eq.trans (g.wlen e)
  apply g.decodeOrder e he w.reverse ((List.reverse_perm _).trans pw)
  intro j hj hk
  have h := hi (w.length-j) (by omega) (by omega)
  have hs := psum pw
  rw [g.wsum] at hs
  have hc := congrArg List.sum (List.take_append_drop (w.length-j) w)
  rw [cat] at hc
  have hcast : ((w.length-j:Nat):Int) = g.n-(j:Int) := by omega
  rw [delta,pref,hcast,Int.sub_mul] at h
  simp only [Data.delta,pref,List.take_reverse,psum (List.reverse_perm _)]
  omega

private theorem cntPerm (a b : List Int) (hl : a.length=b.length)
    (hc : ∀ x, a.count x ≤ b.count x) : a.Perm b := by
  induction a generalizing b with
  | nil => have hb := List.length_eq_zero_iff.mp hl.symm; subst b;exact .nil
  | cons x a ih =>
    have hm : x ∈ b := by
      have hx := hc x
      rw [List.count_cons,if_pos (by simp)] at hx
      exact List.count_pos_iff.mp (by omega)
    have p := List.perm_cons_erase hm
    have hh := p.length_eq
    rw [List.length_cons] at hl hh
    refine (List.Perm.cons x (ih (b.erase x) (by omega) ?_)).trans p.symm
    intro v
    have h := hc v
    rw [p.count_eq,List.count_cons,List.count_cons] at h
    omega

private theorem firstShort (a : List Int) (h : (2:Int) ∈ a) :
    ∃ u v : List Int, a = u ++ 2::v ∧ (2:Int) ∉ u := by
  induction a with
  | nil => simp at h
  | cons x a ih =>
    by_cases he : x=2
    · exact ⟨[],a,by simp [he],by simp⟩
    have hm := (List.mem_cons.mp h).resolve_left (Ne.symm he)
    obtain ⟨u,v,rfl,h0⟩ := ih hm
    exact ⟨x::u,v,rfl,by simp [he, Ne.symm he,h0]⟩

private theorem takePref (l : List Int) (i k : Nat) (h : i ≤ k) :
    pref (l.take k) i = pref l i := by
  simp only [pref,List.take_take,Nat.min_eq_left h]

namespace Data
variable (g : Data)
theorem wallLen : g.walls.length = 2*g.n+2 := (g.totals 1 (.inr rfl) 2).1
theorem wallTwos : g.walls.count 2 = 2 := (g.totals 1 (.inr rfl) 2).2.1
theorem wallPos (x : Int) (h : x ∈ g.walls) : 0 < x := by
  simp only [walls,flat,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil] at h
  have := g.big
  rcases h with (h|h)|h
  · have hh := h.2;omega
  · have := g.workBounds 1 (.inr rfl) _ h; omega
  · simp at h; omega

/-- A 2 on the second side makes the gap *after* that entry one.
    The counting lemma then forbids this entry among the first n. -/
theorem noEarlyShort (a c : List Int) (pa : a.Perm g.walls) (pc : c.Perm g.walls)
    (hi : interlaces a c) : (c.take g.n).count 2 = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨i,hic,he⟩ := List.mem_iff_getElem.mp hm
  rw [List.length_take] at hic
  rw [List.getElem_take] at he
  have hl := pa.length_eq.trans g.wallLen
  have hcl := pc.length_eq.trans g.wallLen
  have hnk : i+1 < a.length := by omega
  have hh : pref c i < pref a (i+1) := by
    by_cases hz : i=0
    · subst i
      have ha : 0 < a.length := by omega
      have h0 := g.wallPos a[0] (pa.mem_iff.mp (List.getElem_mem ha))
      simpa [pref,List.take_succ_eq_append_getElem ha] using h0
    · exact (hi i (by omega) (by omega)).2
  have h0 : pref a (i+1) < pref c (i+1) := (hi _ (by omega) hnk).1
  have hcn : i < c.length := by omega
  have hstep : pref c (i+1) = pref c i + 2 := by
    simp [pref,List.take_succ_eq_append_getElem hcn,cat,he]
  have hh' := g.unitLock a c pa pc (i+1) (by omega) (by omega)
  have hcnt : 0 < (c.take (i+1)).count 2 := by
    rw [List.take_succ_eq_append_getElem hcn,he,List.count_append]
    simp
  omega

theorem noSpare (c : List Int) (pc : c.Perm g.walls)
    (h1 : (c.take g.n).count 2=0) (h2 : (c.take g.n).count g.X=0) :
    (c.take g.n).Perm (g.work 1) := by
  apply cntPerm
  · have hl := pc.length_eq.trans g.wallLen
    rw [List.length_take,g.wlen]
    omega
  intro x
  by_cases he : x=2
  · subst x;omega
  by_cases hv : x=g.X
  · subst x;omega
  have h := cntTake c x g.n
  rw [pc.count_eq] at h
  simpa [walls,flat,List.count_append,List.count_replicate,he,Ne.symm he,hv,Ne.symm hv] using h

theorem wallBack (h : attainable g.walls) : g.pack := by
  obtain ⟨a,c,pa,pc,hi⟩ := h
  have cnt : a.count 2 = 2 := by rw [pa.count_eq,g.wallTwos]
  cases a with
  | nil => simp at cnt
  | cons x a =>
    have hm : 2 ∈ a := by
      rw [List.count_cons] at cnt
      apply List.count_pos_iff.mp
      split at cnt <;> omega
    obtain ⟨l,r,rfl,hno⟩ := firstShort a hm
    let A := x::(l++2::r)
    let j := l.length + 1
    have hj : j < A.length := by simp [j,A]
    have ht : A.take j = x::l := by simp [A,j]
    have hgg : pref A (j+1) = pref A j + 2 := by
      rw [pref,pref,ht]
      unfold A j
      rw [List.take_succ_cons,List.take_append]
      simp [cat];omega
    have h1 : pref A j < pref c j ∧ pref c j < pref A (j+1) := hi _ (by unfold j;omega) hj
    obtain ⟨ha,hc,hd,he⟩ := g.unitLock A c pa pc j (by omega) (by omega)
    have hjn : g.n ≤ j := by omega
    have hc0 : (c.take g.n).count g.X=0 := by
      have hle := cntTake (c.take j) g.X g.n
      rw [List.take_take,Nat.min_eq_left hjn] at hle
      omega
    have py := g.noSpare c pc (g.noEarlyShort A c pa pc hi) hc0
    have hs : l.count 2=0 := List.count_eq_zero.mpr hno
    have hg := g.big
    have pre : ∀ i : Nat, 0<i → i<g.n →
        pref (x::l) i < pref (c.take g.n) i ∧
        pref (c.take g.n) i < pref (x::l) (i+1) := by
      intro i ip il
      rw [← ht,takePref _ i j (by omega),takePref _ (i+1) j (by omega),
          takePref _ i g.n (by omega)]
      exact hi i ip (by omega : i<A.length)
    rw [ht] at ha he
    by_cases hx : x = 2
    · subst x
      rw [List.count_cons, if_pos (by simp)] at he
      rw [List.count_cons, if_neg (by simp; omega : ¬ ((2:Int) == g.X)=true)] at ha
      have eq : l=g.flat := by
        have hh : l.count g.X = l.length := by unfold j at he;omega
        have hl := List.eq_replicate_of_mem (l:=l) (a:=g.X) (fun t h =>
          (List.count_eq_length.mp hh t h).symm)
        rw [show l.length=g.n by omega] at hl;exact hl
      rw [eq] at pre
      apply g.turn 1 (.inr rfl) _ py
      intro i h0 hn
      cases i with
      | zero => omega
      | succ i =>
        have hh := pre _ h0 hn
        have e1 := g.fp i (by omega)
        have e2 := g.fp (i+1) (by omega)
        simp only [pref,List.take_succ_cons,List.sum_cons] at hh
        unfold pref at e1 e2
        rw [delta,pref,Int.ofNat_succ, Int.add_mul,Int.one_mul]
        rw [Int.ofNat_succ, Int.add_mul,Int.one_mul] at e2
        omega
    · rw [List.count_cons,if_neg (by simpa using hx : ¬ (x == (2:Int))=true)] at he
      have eq : x::l=g.flat := by
        have hh : (x::l).count g.X = (x::l).length := by rw [List.length_cons]; unfold j at he;omega
        have hv := List.eq_replicate_of_mem (l:=x::l) (a:=g.X) (fun t h =>
          (List.count_eq_length.mp hh t h).symm)
        rw [show (x::l).length=g.n by omega] at hv;exact hv
      rw [eq] at pre
      apply g.decodeOrder 1 (.inr rfl) _ py
      intro i h0 hn
      have hh := pre i h0 hn
      rw [g.fp _ (by omega),g.fp (i+1) (by omega),Int.ofNat_succ,Int.add_mul,Int.one_mul] at hh
      unfold delta;omega

theorem validOfBounds (p q : List Int) (g0 : Int)
    (hl : p.length=q.length) (hp : 0 < g0+q.sum-p.sum)
    (h : ∀ j : Nat, j<p.length →
      g0+pref q j < pref p (j+1) ∧ pref p (j+1) < g0+pref q (j+1)) :
    validPrefix g0 p q := by
  induction p generalizing q g0 with
  | nil =>
    cases q with
    | nil => simpa [validPrefix] using hp
    | cons b q => simp at hl
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      have h0 := h 0 (by simp)
      simp [pref] at h0
      rw [List.sum_cons,List.sum_cons] at hp
      refine ⟨by omega,by omega, ih q _ (by simpa using hl) (by omega) ?_⟩
      intro j hj
      have hi := h (j+1) (by simpa using hj)
      simp only [pref,List.take_succ_cons,List.sum_cons] at hi ⊢
      omega

theorem wallFwd (hp : g.pack) : attainable g.walls := by
  obtain ⟨y,py,h⟩ := g.headOrder 1 hp
  have hy := py.length_eq.trans (g.wlen _)
  have hsum := psum py
  rw [g.wsum] at hsum
  refine universalZBypass _ g.flat y [2,2] ((py.append_left _).append_right _)
      (validOfBounds _ _ _ (by rw [g.flen,hy]) (by rw [g.fsum];omega) ?_) ?_
  · intro j hj
    rw [g.flen] at hj
    rw [g.fp (j+1) hj,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    constructor
    · by_cases he : j=0
      · subst j;simp [pref];have := g.big;omega
      · have h1 := (h j (by omega) hj).2
        unfold delta at h1;omega
    · by_cases he : j+1=g.n
      · have hh : pref y (j+1)=y.sum := by simp [pref,he,← hy]
        rw [← he,Int.ofNat_succ,Int.add_mul,Int.one_mul] at hsum
        omega
      · have h1 := (h (j+1) (by omega) (by omega)).1
        rw [delta,Int.ofNat_succ,Int.add_mul,Int.one_mul] at h1
        omega
  · intro t ht
    rw [g.fsum];simp at ht;omega

theorem wallReduction : g.pack ↔ attainable g.walls :=
  ⟨g.wallFwd, g.wallBack⟩

#print axioms wallFwd
#print axioms wallBack
#print axioms wallReduction

end Data
end Unary

