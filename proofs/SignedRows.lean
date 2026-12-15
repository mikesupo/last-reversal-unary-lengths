/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
The criterion in terms of signed lists only. Lean 4.19.0 with Std.
Proof development by ChatGPT.
-/
import JoinRows
namespace Unary.Data
open DoubledOrdering

/-- Every prefix, including the full list, is in the closed band. -/
def inBand (b : Int) (u : List Int) : Prop :=
  ∀ i : Nat, i ≤ u.length → 0 ≤ pref u i ∧ pref u i ≤ b

variable (g : Data)

/-- The totals, lengths and range of both local cores are consequences
    of the joint inventory, equal row length and two prefix bands. -/
theorem signedCriterion :
    g.packedRows ↔ ∃ u v : List Int, (u++v).Perm (g.core++g.core) ∧
      u.length = v.length ∧ inBand g.b u ∧ inBand g.b v := by
  constructor
  · rintro ⟨d,e,db,eb,dn,en,p,⟨u,pu,hu⟩,⟨v,pv,hv⟩⟩
    refine ⟨u,v,(pu.append pv).trans p,?_,?_,?_⟩
    · rw [pu.length_eq,pv.length_eq]
      unfold n at dn en
      omega
    · rw [← db];exact hu
    · rw [← eb];exact hv
  · rintro ⟨u,v,p,len,hu,hv⟩
    have l := p.length_eq
    rw [List.length_append,List.length_append] at l
    have sl := psum p
    rw [cat,cat,g.ht] at sl
    have su := (hu u.length (by omega)).2
    have sv := (hv v.length (by omega)).2
    simp only [pref,List.take_length] at su sv
    have rn : ∀ y ∈ u++v, y = -g.b ∨ (0 < y ∧ y ≤ g.b) := by
      intro y hy
      have hy' := p.mem_iff.mp hy
      exact g.range y (by simpa using hy')
    let d : Data := ⟨g.b,u,g.hb,by have := g.hn;omega,by omega,
      fun y hy => rn y (List.mem_append.mpr (.inl hy))⟩
    let e : Data := ⟨g.b,v,g.hb,by have := g.hn;omega,by omega,
      fun y hy => rn y (List.mem_append.mpr (.inr hy))⟩
    have ld : d.n = g.n := by change u.length+1 = g.core.length+1;omega
    have le' : e.n = g.n := by change v.length+1 = g.core.length+1;omega
    exact ⟨d,e,rfl,rfl,ld,le',p,⟨u,List.Perm.refl _,hu⟩,⟨v,List.Perm.refl _,hv⟩⟩

/-- A free permutation of the two copies can be accepted exactly when
    the doubled signed core can be split into two equal-length lists
    whose running sums both stay within the band. -/
theorem doubledSignedRows :
    orderable (g.walls ++ g.walls) ↔ ∃ u v : List Int,
      (u++v).Perm (g.core++g.core) ∧ u.length = v.length ∧
      inBand g.b u ∧ inBand g.b v :=
  g.doubledRowsIff.trans g.signedCriterion

#print axioms signedCriterion
#print axioms doubledSignedRows
end Unary.Data
