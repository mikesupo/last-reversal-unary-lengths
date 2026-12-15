/-
S.A.I.L. | Michael S. Moniz | December 2026
Claude's deletion experiment, strengthened to all m >= 2 via Neon's construction.
Formalization by ChatGPT.
-/
import ThreePartition

namespace Unary
open PrefixArithmetic

theorem adjacentEntries (l : List Int) (x : Int) (lo : ∀ y ∈ l, 1 < y)
    (hx : x ∈ l) (hs : x+1 ∈ l) : attainable l := by
  have p := List.perm_cons_erase hx
  have hs' : x+1 ∈ l.erase x := by
    have h := p.mem_iff.mp hs
    exact (List.mem_cons.mp h).resolve_left (by omega)
  have q := List.perm_cons_erase hs'
  have perm := p.trans (q.cons x)
  refine universalZBypass l [x] [x+1] ((l.erase x).erase (x+1)) perm.symm ?_ ?_
  · have := lo x hx
    simp only [validPrefix];omega
  · intro y hy
    have h := lo y (perm.mem_iff.mpr (by simp [hy]))
    simp only [List.sum_cons,List.sum_nil];omega

def Data.withoutShift (g : Data) : List Int :=
  g.flat ++ g.core.map g.plain ++ [g.H+4,2,2]

theorem noShiftAlways (u : Instance) (hm : 2 ≤ u.m) :
    attainable u.encode.withoutShift := by
  have hr : -u.encode.b ∈ u.encode.core := by
    change -u.b ∈ u.items ++ List.replicate (u.m-1) (-u.b)
    exact List.mem_append.mpr (.inr (List.mem_replicate.mpr ⟨by omega,rfl⟩))
  let g := u.encode
  change attainable g.withoutShift
  change -g.b ∈ g.core at hr
  have hl : g.H = 10*g.n+2 := rfl
  refine adjacentEntries _ (g.H+3) ?_ ?_ ?_
  · intro y hy
    simp only [Data.withoutShift,List.mem_append,List.mem_cons,List.not_mem_nil] at hy
    rcases hy with (h|h)|h
    · have h1 := (List.mem_replicate.mp h).2
      have := g.big;omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have := g.ordinaryHigh z hz;omega
    · have ht : y = g.H + 4 ∨ y = 2 := by simpa using h
      omega
  · have hz : g.plain (-g.b)=g.H+3 := by simp [Data.plain,Data.X,Int.mul_neg];omega
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨-g.b,hr,hz⟩))))
  · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl (by omega))))

#print axioms adjacentEntries
#print axioms noShiftAlways

end Unary
