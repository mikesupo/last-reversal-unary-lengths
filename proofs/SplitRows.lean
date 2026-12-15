/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
ChatGPT proof development for the generic doubled encoding.
The private counting, first-short, prefix and unweaving helpers are
reused from the reviewed UnaryWalls and UnaryAlternating modules.
No per-class copy of the global item multiset is assumed.
-/
import RowData

namespace Unary.Data
open PrefixArithmetic DoubledOrdering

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

private theorem unweave (n : Nat) (w : List Int) (g : Int)
    (hl : w.length = 2*n) (h : accepts g w) :
    ∃ a c : List Int, (a++c).Perm w ∧ a.length=n ∧ c.length=n ∧
      a.sum = g + c.sum ∧ ∀ j : Nat, j < n →
      (j = 0 ∨ pref a j < g + pref c j) ∧ g + pref c j < pref a (j+1) := by
  induction n generalizing w g with
  | zero =>
    simp at hl;subst w
    rw [accepts] at h
    exact ⟨[],[],.nil,rfl,rfl,by simp [h],by simp⟩
  | succ n ih =>
    cases w with
    | nil => simp at hl;omega
    | cons x w =>
      cases w with
      | nil => simp at hl;omega
      | cons y w =>
        simp only [List.length_cons] at hl
        have hh : w.length=2*n := by omega
        have p : 0<x-g := h.1 (by simp)
        let r := y-(x-g)
        have q : 0<n → 0<r := by
          intro nn
          exact h.2.1 (by intro he;rw [he,List.length_nil] at hh;omega)
        obtain ⟨a,c,hp,ha,hc,hs,hi⟩ := ih w r hh h.2.2
        refine ⟨x::a,y::c,?_,by simp [ha],by simp [hc],?_,?_⟩
        · exact List.Perm.cons _ (List.perm_middle.trans (hp.cons y))
        · rw [List.sum_cons,List.sum_cons]; unfold r at hs;omega
        · intro j hj
          cases j with
          | zero => simp [pref];omega
          | succ i =>
            have h1 := hi i (by omega)
            have h2 := q (by omega)
            simp only [pref,List.take_succ_cons,List.sum_cons] at h1 ⊢
            by_cases he : i=0
            · subst i
              simp only [List.take_zero,List.sum_nil] at h1 ⊢
              unfold r at *;omega
            · unfold r at *;omega


variable (g : Data)

private theorem rightNoShort (a c : List Int)
    (p : (a++c).Perm (g.walls++g.walls))
    (la : a.length = g.walls.length) (lc : c.length = g.walls.length)
    (hs : a.sum = c.sum) (hi : interlaces a c) : (c.take g.n).count 2 = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨i,hic,he⟩ := List.mem_iff_getElem.mp hm
  rw [List.length_take] at hic
  rw [List.getElem_take] at he
  have hl := la.trans g.wallLen
  have hcl := lc.trans g.wallLen
  have hnk : i+1 < a.length := by omega
  have hh : pref c i < pref a (i+1) := by
    by_cases hz : i=0
    · subst i
      have ha : 0 < a.length := by omega
      have hh := p.mem_iff.mp (List.mem_append.mpr (.inl (List.getElem_mem ha)))
      have h0 := g.wallPos a[0] (by simpa using hh)
      simpa [pref,List.take_succ_eq_append_getElem ha] using h0
    · exact (hi i (by omega) (by omega)).2
  have h0 : pref a (i+1) < pref c (i+1) := (hi _ (by omega) hnk).1
  have hcn : i < c.length := by omega
  have hstep : pref c (i+1) = pref c i + 2 := by
    simp [pref,List.take_succ_eq_append_getElem hcn,cat,he]
  have hh' := g.doubleUnitGap a c p la lc hs (i+1) (by omega) (by omega)
  have hcnt : 0 < (c.take (i+1)).count 2 := by
    rw [List.take_succ_eq_append_getElem hcn,he,List.count_append]
    simp
  omega

/-- The first n entries of c exhaust its nonflat, nonshort positions. -/
private theorem rightShape (c : List Int)
    (lc : c.length = g.walls.length)
    (ht : c.count 2 = 2) (hx : c.count g.X = g.n)
    (h2 : (c.take g.n).count 2 = 0) (hX : (c.take g.n).count g.X = 0) :
    c.Perm (g.flat ++ c.take g.n ++ [2,2]) := by
  have len := lc.trans g.wallLen
  have bigX := g.big
  apply List.Perm.symm
  apply cntPerm
  · simp only [List.length_append, g.flen, List.length_take, List.length_cons, List.length_nil]
    omega
  intro y
  have ne : g.X ≠ 2 := by omega
  by_cases h : y = 2
  · subst y
    simp [flat, List.count_append, List.count_replicate, ht,h2,ne,Ne.symm ne]
  by_cases h' : y = g.X
  · subst y
    simp [flat, List.count_append,List.count_replicate,hx,hX,ne,Ne.symm ne]
  simpa [flat,List.count_append,List.count_replicate,h,h',Ne.symm h,Ne.symm h'] using
    cntTake c y g.n

/-- Recover a packable local instance from the second class, with its full inventory. -/
theorem recoverSecond (a c : List Int)
    (p : (a++c).Perm (g.walls++g.walls))
    (la : a.length = g.walls.length) (lc : c.length = g.walls.length)
    (hs : a.sum = c.sum) (hi : interlaces a c) :
    ∃ d : Data, d.b = g.b ∧ d.n = g.n ∧ c.Perm d.walls ∧ d.pack := by
  have total := psum p
  rw [cat,cat] at total
  have cs : c.sum = g.walls.sum := by omega
  have pc := (List.perm_append_comm (l₁:=c) (l₂:=a)).trans p
  obtain ⟨cnt,_,_⟩ := g.halfSelection a c p la 0 (.inl rfl) (by omega)
  obtain ⟨ct,_,cx⟩ := g.halfSelection c a pc lc 0 (.inl rfl) (by omega)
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
    obtain ⟨ha,hc,hd,he⟩ := g.doubleUnitGap A c p la lc hs j (by omega) (by omega)
    have hjn : g.n ≤ j := by omega
    have hc0 : (c.take g.n).count g.X=0 := by
      have hle := cntTake (c.take j) g.X g.n
      rw [List.take_take,Nat.min_eq_left hjn] at hle
      omega
    have side := g.rightShape c lc ct (by omega) (g.rightNoShort A c p la lc hs hi) hc0
    suffices band : (∀ i : Nat, 0<i → i<g.n →
        0 < g.delta (c.take g.n) i ∧ g.delta (c.take g.n) i < g.X) ∨
        (∀ i : Nat, 0<i → i<g.n →
        2-g.X < g.delta (c.take g.n) i ∧ g.delta (c.take g.n) i < 2) by
      obtain ⟨d,db,dn,_,_,dx,pw,ok⟩ := g.decodeOwnHalf c A _ pc lc cs side band
      refine ⟨d,db,dn,?_,ok⟩
      have df : d.flat = g.flat := by simp only [flat,dn,dx]
      rw [walls,df]
      exact side.trans ((pw.append_left _).append_right _)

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
      right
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
      left
      intro i h0 hn
      have hh := pre i h0 hn
      rw [g.fp _ (by omega),g.fp (i+1) (by omega),Int.ofNat_succ,Int.add_mul,Int.one_mul] at hh
      unfold delta;omega

#print axioms recoverSecond

/-- The free doubled instance may redistribute signed steps. Each local
    core has length n-1 and sum b, and each receives one reserved reset. -/
def packedRows : Prop :=
  ∃ d e : Data, d.b = g.b ∧ e.b = g.b ∧ d.n = g.n ∧ e.n = g.n ∧
    (d.core ++ e.core).Perm (g.core ++ g.core) ∧ d.pack ∧ e.pack

private theorem countPlain (u : List Int) (x : Int) :
    (u.map g.plain).count (g.plain x) = u.count x := by
  induction u with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    by_cases h : y = x
    · subst y; simp
    have neq : g.plain y ≠ g.plain x := by
      intro he
      unfold plain at he
      apply h
      exact Int.eq_of_mul_eq_mul_left (show g.D ≠ 0 by have := g.dp; omega)
        (show g.D*y = g.D*x by omega)
    simp [h,Ne.symm h,neq,Ne.symm neq]

/-- Numeric and signed inventory equalities are interchangeable even
    when item multiplicities differ between the two classes. -/
theorem jointInventory (d e : Data) (db : d.b = g.b) (eb : e.b = g.b)
    (dn : d.n = g.n) (en : e.n = g.n) :
    (d.walls ++ e.walls).Perm (g.walls ++ g.walls) ↔
    (d.core ++ e.core).Perm (g.core ++ g.core) := by
  have df : d.flat = g.flat := by simp only [flat,X,D,H,db,dn]
  have ef : e.flat = g.flat := by simp only [flat,X,D,H,eb,en]
  have dp' : d.plain = g.plain := by funext z; simp only [plain,X,D,H,db,dn]
  have ep' : e.plain = g.plain := by funext z; simp only [plain,X,D,H,eb,en]
  have ds : d.special 1 = g.special 1 := by simp only [special,H,dn]
  have es : e.special 1 = g.special 1 := by simp only [special,H,en]
  have key (v : Int) :
      (d.walls ++ e.walls).count v = (g.walls ++ g.walls).count v ↔
      ((d.core ++ e.core).map g.plain).count v = ((g.core ++ g.core).map g.plain).count v := by
    simp only [walls, work, df, ef, dp', ep', ds, es, List.map_append, List.count_append]
    omega
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro x
    have ht := (key (g.plain x)).mp (h.count_eq _)
    rw [g.countPlain, g.countPlain] at ht
    exact ht
  · intro h
    apply List.perm_iff_count.mpr
    intro x
    exact (key x).mpr ((h.map g.plain).count_eq _)

private theorem revPref (l : List Int) (i : Nat) :
    pref l.reverse i = l.sum - pref l (l.length-i) := by
  have h := congrArg List.sum (List.take_append_drop (l.length-i) l)
  rw [cat] at h
  simp only [pref,List.take_reverse,psum (List.reverse_perm _)]
  omega

private theorem turnClasses (a c : List Int) (len : a.length=c.length) (hs : a.sum=c.sum)
    (hi : ∀ j : Nat, j < a.length →
      (j=0 ∨ pref a j < pref c j) ∧ pref c j < pref a (j+1)) :
    interlaces c.reverse a.reverse := by
  intro j hj hk
  rw [List.length_reverse] at hk
  change pref c.reverse j < pref a.reverse j ∧ pref a.reverse j < pref c.reverse (j+1)
  rw [revPref, revPref, revPref, ← len]
  have h := hi (a.length-j) (by omega)
  have h' := hi (a.length-(j+1)) (by omega)
  rw [show a.length-(j+1)+1=a.length-j by omega] at h'
  omega

/-- Page 8, necessity. No decomposition or prefix band is assumed. -/
theorem doubledBack (h : orderable (g.walls ++ g.walls)) : g.packedRows := by
  obtain ⟨w,pw,hw⟩ := h
  have sz : w.length = 2*g.walls.length := by
    rw [pw.length_eq,List.length_append];omega
  obtain ⟨a,c,hp,la,lc,hs,hi⟩ := unweave _ w 0 sz hw
  simp only [Int.zero_add] at hs hi
  have p := hp.trans pw
  have q : (c.reverse ++ a.reverse).Perm (g.walls ++ g.walls) :=
    ((List.reverse_perm _).append (List.reverse_perm _)).trans
      (List.perm_append_comm.trans p)
  have hac : interlaces a c := by
    intro j hj hk
    have h := hi j (by omega)
    exact ⟨h.1.resolve_left (by omega),h.2⟩
  have hca := turnClasses a c (la.trans lc.symm) hs (by
    intro j hj
    exact hi j (by omega))
  obtain ⟨d,db,dn,pd,hd⟩ := g.recoverSecond a c p la lc hs hac
  obtain ⟨e,eb,en,pe,he⟩ := g.recoverSecond _ _ q
    (by rw [List.length_reverse,lc]) (by rw [List.length_reverse,la])
    (by rw [psum (List.reverse_perm _),psum (List.reverse_perm _),hs]) hca
  refine ⟨d,e,db,eb,dn,en,(g.jointInventory d e db eb dn en).mp ?_,hd,he⟩
  have h' : a.Perm e.walls := (List.reverse_perm a).symm.trans pe
  exact (pd.append h').symm.trans (List.perm_append_comm.trans p)

#print axioms jointInventory
#print axioms doubledBack
end Unary.Data
