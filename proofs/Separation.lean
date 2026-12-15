/-
S.A.I.L. | Michael S. Moniz | December 14, 2026
A counterexample to the general converse proposed in Claude's section 7.
Construction and formalization by ChatGPT. Lean 4.19.0. Std only.
-/
import ThreePartition

namespace Unary.Separation
open PrefixArithmetic DoubledOrdering

def u : Instance where
  items := [13,14,15,16,17,17,19,19,23]
  b := 51
  m := 3
  hb := by decide
  hm := by decide
  len := by decide
  total := by decide
  sizes := by decide

private theorem companions (w : List Int) (h : triples 51 w) (hc : w.count 14 = 1) :
    ∃ y ∈ w, ∃ z ∈ w, y ≠ 14 ∧ z ≠ 14 ∧ 14+y+z=51 := by
  match w with
  | [] => simp at hc
  | [_] => simp [triples] at h
  | [_,_] => simp [triples] at h
  | x::y::z::v =>
    rw [triples] at h
    simp only [List.count_cons, beq_iff_eq] at hc
    have sum := h.1
    by_cases hx : x = 14
    · exact ⟨y,by simp,z,by simp,by intro hy; simp [hx,hy] at hc <;> omega,
        by intro hz; simp [hx,hz] at hc <;> omega,by omega⟩
    by_cases hy : y = 14
    · exact ⟨x,by simp,z,by simp,hx,by intro hz; simp [hy,hz] at hc <;> omega,by omega⟩
    by_cases hz : z = 14
    · exact ⟨x,by simp,y,by simp,hx,hy,by omega⟩
    obtain ⟨a,ha,b,hb,t⟩ := companions v h.2 (by simpa [hx,hy,hz] using hc)
    exact ⟨a,by simp [ha],b,by simp [hb],t⟩

theorem noTriples : ¬threePartition u.items u.b := by
  rintro ⟨w,p,h⟩
  have f : ∀ y ∈ u.items, ∀ z ∈ u.items, y ≠ 14 → z ≠ 14 → 14+y+z ≠ 51 := by decide
  obtain ⟨y,hy,z,hz,ny,nz,eq⟩ := companions w h ((p.count_eq _).trans (by decide))
  exact f y (p.mem_iff.mp hy) z (p.mem_iff.mp hz) ny nz eq

def L := u.encode.walls

def w : List Int :=
  [18482,23165,18482,23885,18482,26765,18482,125,
   18482,23165,18482,25325,18482,25325,18482,125,
   18482,23525,18482,23525,18482,26765,18482,90,2,2,2,2,
   90,18482,24605,18482,24605,18482,24605,18482,
   125,18482,25325,18482,24245,18482,24245,18482,
   125,18482,25325,18482,24605,18482,23885,18482]

private def test (r : Int) : List Int → Bool
  | [] => decide (r = 0)
  | x::xs => (xs.isEmpty || decide (0 < x-r)) && test (x-r) xs

private theorem sound (r : Int) (v : List Int) (h : test r v = true) : accepts r v := by
  induction v generalizing r with
  | nil => simpa [accepts,test] using h
  | cons x xs ih =>
    simp [test] at h
    exact ⟨fun hn => h.1.resolve_left hn, ih _ h.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem separates :
    L.length = 26 ∧ L.count 2 = 2 ∧ (∀ x ∈ L, 0 < x) ∧
    orderable (L++L) ∧ ¬attainable L := by
  exact ⟨by decide, by decide, by decide, ⟨w,by decide,sound _ _ (by decide)⟩,
    fun h => noTriples (u.strongWall.mpr h)⟩

#print axioms noTriples
#print axioms separates
end Unary.Separation
