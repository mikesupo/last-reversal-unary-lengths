/-
S.A.I.L. | Michael S. Moniz | Unary 04, 14 December 2026
Proof development by ChatGPT following Neon's review of pages 8–10.
Groups are lists. Membership of the flattened list is always by permutation.
-/
import SignedRows
namespace Unary
open DoubledOrdering

def groups (B : Int) (ts : List (List Int)) : Prop :=
  ∀ t ∈ ts, t.sum = B ∧ ∀ x ∈ t, 0 < x

def HasExactPacking (A : List Int) (B : Int) : Prop :=
  ∃ ts, ts.flatten.Perm A ∧ groups B ts

theorem groupNonempty {B : Int} (hb : 0 < B) {ts : List (List Int)}
    (ht : groups B ts) {t} (hm : t ∈ ts) : t ≠ [] := by
  intro h
  have := (ht t hm).1
  subst t
  simp at this
  omega

theorem groupsAppend {B : Int} {ts us : List (List Int)} (ht : groups B ts)
    (hu : groups B us) : groups B (ts++us) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact ht _ h
  · exact hu _ h

/-- The accumulator holds exactly the positive part since the previous reset. -/
private theorem scan (B : Int) (hb : 0 < B) (w a : List Int)
    (ha : ∀ x ∈ a, 0 < x)
    (hw : ∀ x ∈ w, x = -B ∨ 0 < x)
    (hs : a.sum+w.sum=0)
    (h : ∀ i, 0 ≤ a.sum+pref w i ∧ a.sum+pref w i ≤ B) :
    ∃ ts, ts.flatten = a ++ w.filter positive ∧ groups B ts ∧
      ts.flatten.length + ts.length = a.length + w.length := by
  induction w generalizing a with
  | nil =>
    have hnil : a=[] := by
      have pos : ∀ t : List Int, (∀ x ∈ t, 0<x) → t=[] ∨ 0<t.sum := by
        intro t
        induction t with
        | nil => simp
        | cons x t ih =>
          intro ht
          have hx := ht x (by simp)
          have hh := ih (fun y hy => ht y (by simp [hy]))
          right
          rw [List.sum_cons]
          rcases hh with rfl|hh
          · simp [hx]
          · omega
      have := pos a ha
      rw [List.sum_nil] at hs
      exact this.resolve_right (by omega)
    subst a
    exact ⟨[],by simp,by simp [groups],by simp⟩
  | cons x w ih =>
    have ht := fun y hy => hw y (List.mem_cons_of_mem x hy)
    have hnext (i : Nat) := h (i+1)
    simp only [pref,List.take_succ_cons,List.sum_cons] at hnext
    rw [List.sum_cons] at hs
    rcases hw x (by simp) with ex|hx
    · subst x
      have h0 := h 0
      have h1 := h 1
      simp [pref] at h0 h1
      have eq : a.sum=B := by omega
      obtain ⟨ts,pe,ok,len⟩ := ih [] (by simp) ht (by simp;omega) (by
        intro i
        have hi := hnext i
        simp only [List.sum_nil,pref];omega)
      refine ⟨a::ts,?_,?_,?_⟩
      · rw [List.flatten_cons,pe,List.nil_append,List.filter_cons,
          if_neg (by simp [positive]; omega : ¬ positive (-B) = true)]
      · intro t hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact ⟨eq,ha⟩
        · exact ok _ hm
      · simp only [List.flatten_cons,List.length_append,List.length_cons,List.length_nil] at len ⊢
        omega
    · obtain ⟨ts,pe,ok,len⟩ := ih (a++[x]) (by
        intro z hz
        rcases List.mem_append.mp hz with h|h
        · exact ha z h
        · simpa using (List.mem_singleton.mp h).symm ▸ hx) ht
        (by rw [cat,List.sum_cons,List.sum_nil];omega)
        (by intro i; have hi := hnext i
            rw [cat,List.sum_cons,List.sum_nil,pref];omega)
      refine ⟨ts,?_,ok,?_⟩
      · rw [pe,List.filter_cons,if_pos (by simp [positive,hx] : positive x = true),List.append_assoc]
        rfl
      · simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
        omega

theorem splitCore (d : Data) (hp : d.pack) :
    ∃ ts, ts.flatten.Perm (d.core.filter positive) ∧ groups d.b ts ∧
       ts.flatten.length + ts.length = d.n := by
  obtain ⟨w,p,h⟩ := (packBand d).mp hp
  have hs := psum p
  rw [cat,d.ht,List.sum_cons,List.sum_nil] at hs
  have hw : ∀ x ∈ w, x = -d.b ∨ 0 < x := by
    intro x hx
    rcases List.mem_append.mp (p.mem_iff.mp hx) with h|h
    · have := d.range x h;omega
    · exact .inl (List.mem_singleton.mp h)
  obtain ⟨ts,pe,ok,len⟩ := scan d.b d.hb w [] (by simp) hw
      (by simp;omega) (by intro j;simpa using h j)
  have ht := p.filter positive
  have no : ¬ 0 < -d.b := by have := d.hb;omega
  rw [List.filter_append] at ht
  have hnil : [-d.b].filter positive = [] := by simp [positive,no]
  rw [hnil,List.append_nil] at ht
  refine ⟨ts,by rw [pe,List.nil_append];exact ht,ok,?_⟩
  rw [len,p.length_eq,List.length_append];simp [Data.n]

/-- Theorem 3 gives exact groups on both sides. Equal numbers of resets are not needed. -/
theorem rowsToPacking (g : Data) (hr : g.packedRows) :
    HasExactPacking (g.core.filter positive ++ g.core.filter positive) g.b := by
  obtain ⟨d,e,db,eb,_,_,p,hd,he⟩ := hr
  obtain ⟨ts,pt,gt,_⟩ := splitCore d hd
  obtain ⟨us,pu,gu,_⟩ := splitCore e he
  rw [db] at gt
  rw [eb] at gu
  refine ⟨ts++us,?_,groupsAppend gt gu⟩
  have hh := p.filter positive
  rw [List.filter_append,List.filter_append] at hh
  rw [List.flatten_append]
  exact (pt.append pu).trans hh

#print axioms rowsToPacking
end Unary
