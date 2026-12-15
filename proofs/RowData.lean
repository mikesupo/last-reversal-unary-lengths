/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
Page 8 lemmas by ChatGPT following Claude's Unary 02 review.
For Lean 4.19.0. Separate from the reviewed eleven files.
This is the row reconstruction step, conditional on isolating the row
and obtaining its prefix bounds. It does not prove the whole appendix.
-/
import DoubleCounts

namespace Unary.Data
variable (g : Data)

/-- Lift supported numeric entries, with unrestricted multiplicity. -/
private theorem liftRow (u : List Int)
    (h : ∀ x ∈ u, x ∈ g.core.map g.plain) :
    ∃ z : List Int, u = z.map g.plain ∧ ∀ y ∈ z, y ∈ g.core := by
  induction u with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x u ih =>
    obtain ⟨a,ha,he⟩ := List.mem_map.mp (h x (by simp))
    obtain ⟨z,hz,hsub⟩ := ih (by
      intro y hy
      exact h y (List.mem_cons.mpr (.inr hy)))
    refine ⟨a::z, by rw [List.map_cons,he,hz], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ha
    · exact hsub y hmem

/-- Build the local Data from the numeric Y entries of a single row.
Membership here is support only. The row may repeat an item that occurs
just once in the original list and may have a different reset count. -/
theorem rowData (w : List Int) (hl : w.length = g.n)
    (hs : w.sum = (g.n:Int)*g.X + 1)
    (hone : w.count (g.special 1) = 1)
    (hmem : ∀ y ∈ w, y ∈ g.work 1) :
    ∃ d : Data, d.b = g.b ∧ d.n = g.n ∧ d.D = g.D ∧ d.H = g.H ∧
      d.X = g.X ∧ w.Perm (d.work 1) := by
  have hspecial : g.special 1 ∈ w := List.count_pos_iff.mp (by omega)
  let u := w.erase (g.special 1)
  have hperm : w.Perm (g.special 1 :: u) := List.perm_cons_erase hspecial
  have hcount := hperm.count_eq (g.special 1)
  rw [List.count_cons,if_pos (by simp)] at hcount
  have hno : g.special 1 ∉ u := List.count_eq_zero.mp (by omega)
  have hsupp : ∀ y ∈ u, y ∈ g.core.map g.plain := by
    intro y hy
    have hy' := hmem y (hperm.mem_iff.mpr (List.mem_cons.mpr (.inr hy)))
    rw [work,List.mem_append,List.mem_singleton] at hy'
    rcases hy' with h | h
    · exact h
    · exact False.elim (hno (h ▸ hy))
  obtain ⟨z,hz,hsub⟩ := g.liftRow u hsupp
  have hw : w.Perm (z.map g.plain ++ [g.special 1]) := by
    rw [← hz]
    exact hperm.trans (List.perm_append_comm (l₁:=[g.special 1]) (l₂:=u))
  have hn := hw.length_eq
  rw [hl,List.length_append,List.length_map,List.length_cons,List.length_nil] at hn
  have hn' : (g.n:Int) = (z.length:Int)+1 := by omega
  have hcalc : g.D*z.sum = g.D*g.b := by
    have h := psum hw
    rw [hs,cat,g.plainSum,hn',Int.add_mul,Int.one_mul,
        List.sum_cons,List.sum_nil,special] at h
    have hx : g.X = g.D*g.b+g.H := rfl
    omega
  have ht : z.sum = g.b := by
    have hd := g.dp
    by_cases lo : z.sum < g.b
    · have hm := Int.mul_le_mul_of_nonneg_left
        (show z.sum+1 ≤ g.b by omega) (show 0 ≤ g.D by omega)
      rw [Int.mul_add,Int.mul_one] at hm
      omega
    by_cases hi : g.b < z.sum
    · have hm := Int.mul_le_mul_of_nonneg_left
        (show g.b+1 ≤ z.sum by omega) (show 0 ≤ g.D by omega)
      rw [Int.mul_add,Int.mul_one] at hm
      omega
    omega
  let d : Data := ⟨g.b,z,g.hb,by have := g.hn4; omega,ht,
    fun y hy => g.range y (hsub y hy)⟩
  have dn : d.n = g.n := hn.symm
  have db : d.b = g.b := rfl
  have dd : d.D = g.D := by simp only [D,dn]
  have dh : d.H = g.H := by simp only [H,dn]
  have dx : d.X = g.X := by simp only [X,dd,dh,db]
  have dp' : d.plain = g.plain := by
    funext y
    simp only [plain,dx,dd]
  have ds : d.special 1 = g.special 1 := by simp only [special,dh,dn]
  refine ⟨d,db,dn,dd,dh,dx,?_⟩
  change w.Perm (z.map d.plain ++ [d.special 1])
  rw [dp',ds]
  exact hw

/-- A balanced half of a doubled input. The indicated decomposition
isolates the Y entries w but imposes no one-copy condition on their values.
The two alternatives are the forward and reversed integer bands on page 4. -/
theorem decodeOwnHalf (l r w : List Int)
    (p : (l++r).Perm (g.walls++g.walls))
    (hl : l.length = g.walls.length) (hs : l.sum = g.walls.sum)
    (side : l.Perm (g.flat ++ w ++ [2,2]))
    (band : (∀ i : Nat, 0<i → i<g.n → 0 < g.delta w i ∧ g.delta w i < g.X) ∨
            (∀ i : Nat, 0<i → i<g.n → 2-g.X < g.delta w i ∧ g.delta w i < 2)) :
    ∃ d : Data, d.b = g.b ∧ d.n = g.n ∧ d.D = g.D ∧ d.H = g.H ∧
      d.X = g.X ∧ w.Perm (d.work 1) ∧ d.pack := by
  obtain ⟨h2,hf,hx⟩ := g.halfSelection l r p hl 0 (.inl rfl) (by omega)
  have hr := g.srange 1 (.inr rfl)
  have len := side.length_eq
  rw [hl,g.wallLen,List.length_append,List.length_append,g.flen] at len
  have wl : w.length = g.n := by simp only [List.length_cons,List.length_nil] at len; omega
  have sm := psum side
  rw [hs,walls,cat,cat,cat,cat,g.wsum] at sm
  have ws : w.sum = (g.n:Int)*g.X+1 := by omega
  obtain ⟨_,two,xs,sp⟩ := g.totals 1 (.inr rfl) 2
  change g.walls.count 2 = 2 at two
  change g.walls.count g.X = g.n at xs
  change g.walls.count (g.special 1) = 1 at sp
  have same (x : Int) (he : l.count x = g.walls.count x) :
      w.count x = (g.work 1).count x := by
    rw [side.count_eq,walls] at he
    simp only [List.count_append] at he
    omega
  have w2 : (2:Int) ∉ w := by
    apply List.count_eq_zero.mp
    rw [same 2 (by omega)]
    exact List.count_eq_zero.mpr (by
      intro h
      have := g.workBounds 1 (.inr rfl) _ h
      omega)
  have wx : g.X ∉ w := by
    apply List.count_eq_zero.mp
    rw [same g.X (by omega)]
    exact List.count_eq_zero.mpr (by
      intro h
      have := g.workBounds 1 (.inr rfl) _ h
      omega)
  have wf : w.count (g.special 1) = 1 := by
    have hplain : (g.core.map g.plain).count (g.special 1) = 0 :=
      List.count_eq_zero.mpr (by
        intro h
        obtain ⟨z,hz,he⟩ := List.mem_map.mp h
        have := g.ordinaryHigh z hz
        omega)
    rw [same (g.special 1) (by omega),work,List.count_append,hplain]
    simp
  have wm : ∀ y ∈ w, y ∈ g.work 1 := by
    intro y hy
    have hyl : y ∈ l := side.mem_iff.mpr (List.mem_append.mpr
      (.inl (List.mem_append.mpr (.inr hy))))
    have hyw : y ∈ g.walls := by
      have hh := p.mem_iff.mp (List.mem_append.mpr (.inl hyl))
      simpa using hh
    simp only [walls,flat,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil] at hyw
    rcases hyw with (h|h)|h
    · have he : y = g.X := h.2
      exact False.elim (wx (he ▸ hy))
    · exact h
    · have he : y = 2 := by simpa using h
      exact False.elim (w2 (he ▸ hy))
  obtain ⟨d,db,dn,dd,dh,dx,pw⟩ := g.rowData w wl ws wf wm
  refine ⟨d,db,dn,dd,dh,dx,pw,?_⟩
  rcases band with hp | hp
  · apply d.decodeOrder 1 (.inr rfl) w pw
    intro i h0 hi
    have h := hp i h0 (by omega)
    simp only [delta,dx] at h ⊢
    omega
  · apply d.turn 1 (.inr rfl) w pw
    intro i h0 hi
    have h := hp i h0 (by omega)
    simp only [delta,dx] at h ⊢
    omega

#print axioms rowData
#print axioms decodeOwnHalf
end Unary.Data
