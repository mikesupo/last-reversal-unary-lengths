import UnaryWalls
namespace Unary
open PrefixArithmetic DoubledOrdering

/-- Starting after some pairs with residual g, take entries alternately from A and B. -/
private theorem weave (A B : List Int) (g : Int)
    (hl : A.length = B.length) (hs : A.sum = g+B.sum)
    (bounds : ∀ j : Nat, j < A.length →
      (j = 0 ∨ (A.take j).sum < g + (B.take j).sum) ∧
      g + (B.take j).sum < (A.take (j+1)).sum) :
    ∃ w : List Int, w.Perm (A++B) ∧ accepts g w := by
  induction A generalizing B g with
  | nil =>
    cases B with
    | nil => exact ⟨[], List.Perm.refl _, by simpa [accepts] using hs.symm⟩
    | cons b B => simp at hl
  | cons a A ih =>
    cases B with
    | nil => simp at hl
    | cons b B =>
      have len : A.length = B.length := by simpa using hl
      let r := b - (a-g)
      have sum : A.sum = r+B.sum := by
        rw [List.sum_cons, List.sum_cons] at hs
        unfold r
        omega
      have pos : 0 < a-g := by
        have h := (bounds 0 (by simp)).2
        simp at h
        omega
      have sub : ∀ j : Nat, j < A.length →
          (j = 0 ∨ (A.take j).sum < r + (B.take j).sum) ∧
          r + (B.take j).sum < (A.take (j+1)).sum := by
        intro j hj
        have h := bounds (j+1) (by simp [hj])
        simp only [List.take_succ_cons, List.sum_cons] at h
        unfold r
        omega
      obtain ⟨w, hw, ha⟩ := ih B r len sum sub
      have rp : w ≠ [] → 0 < r := by
        intro hn
        have hlw := hw.length_eq
        rw [List.length_append] at hlw
        have hp : 0 < w.length := List.length_pos_iff.mpr hn
        have h := (bounds 1 (by rw [List.length_cons]; omega)).1
        simp at h
        unfold r
        omega
      refine ⟨a::b::w, ?_, ?_⟩
      · exact List.Perm.cons a ((hw.cons b).trans List.perm_middle.symm)
      · exact ⟨fun _ => pos, rp, ha⟩


/-- Recover both position classes of the single order. No restriction on their content. -/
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

namespace Data
variable (g : Data)

theorem freeBack (h : orderable g.free) : g.pack := by
  obtain ⟨w,p,ok⟩ := h
  have hw : w.length = 2*g.n := by
    rw [p.length_eq,free,List.length_append,g.flen,g.wlen];omega
  obtain ⟨a,c,hp,ha,hc,hs,hi⟩ := unweave g.n w 0 hw ok
  simp only [Int.zero_add] at hs hi
  rcases g.parityLock a c (hp.trans p) (ha.trans hc.symm) hs with ⟨h1,h2⟩|⟨h1,h2⟩
  · subst a
    apply g.decodeOrder 0 (.inl rfl) c h2
    intro j hj hk
    have h := hi j hk
    rw [g.fp j (by omega),g.fp (j+1) (by omega),Int.ofNat_succ,Int.add_mul,Int.one_mul] at h
    unfold delta;omega
  · subst c
    apply g.turn 0 (.inl rfl) a h2
    intro j hj hk
    cases j with
    | zero => omega
    | succ i =>
      have h := hi _ hk
      have h' := (hi i (by omega)).2
      rw [g.fp _ (by omega),Int.ofNat_succ,Int.add_mul,Int.one_mul] at h
      rw [g.fp _ (by omega)] at h'
      rw [delta,Int.ofNat_succ,Int.add_mul,Int.one_mul]
      omega

theorem freeFwd (h : g.pack) : orderable g.free := by
  obtain ⟨w,p,b⟩ := g.headOrder 0 h
  have hl := p.length_eq.trans (g.wlen _)
  have hs := psum p
  rw [g.wsum,Int.add_zero] at hs
  have hb : ∀ j : Nat, j < g.flat.length →
      (j = 0 ∨ (g.flat.take j).sum < 0 + (w.take j).sum) ∧
      0 + (w.take j).sum < (g.flat.take (j+1)).sum := by
    intro j hj
    rw [g.flen] at hj
    by_cases h0 : j=0
    · subst j
      have h1 := g.fp 1 (by have := g.hn4;omega)
      simp only [pref,Int.natCast_one,Int.one_mul] at h1
      simp [h1]; have := g.big; omega
    · have h1 := g.fp j (by omega)
      have h2 := g.fp (j+1) hj
      have hb' := b j (by omega) hj
      simp only [delta,pref,Int.ofNat_succ,Int.add_mul,Int.one_mul] at hb' h1 h2
      omega
  obtain ⟨v,pv,hv⟩ := weave g.flat w 0 (by rw [hl,g.flen]) (by rw [g.fsum,hs,Int.zero_add]) hb
  exact ⟨v,pv.trans (p.append_left _),hv⟩

theorem freeReduction : g.pack ↔ orderable g.free :=
  ⟨g.freeFwd, g.freeBack⟩

#print axioms freeBack
#print axioms freeFwd
#print axioms freeReduction

end Data
end Unary

