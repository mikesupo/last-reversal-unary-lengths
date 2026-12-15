/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
ChatGPT proof development. Join two independently packed rows at a
gap of one to obtain a single order of the doubled wall list.
-/
import SplitRows

namespace Unary.Data
open PrefixArithmetic DoubledOrdering

/-- Two arbitrary heads can meet at a common residual. Starting with
    a compatible tail, prepend the head in its forward orientation. -/
private theorem prependHead (P Q : List Int) (g : Int)
    (h : validPrefix g P Q) (tail : List Int)
    (ht : accepts (g+Q.sum-P.sum) tail) :
    ∃ w, w.Perm (P++Q++tail) ∧ accepts g w := by
  induction P generalizing Q g with
  | nil =>
    cases Q with
    | nil => exact ⟨tail,List.Perm.refl _,by simpa using ht⟩
    | cons q Q => exact False.elim h
  | cons p P ih =>
    cases Q with
    | nil => exact False.elim h
    | cons q Q =>
      obtain ⟨hp,hq,h⟩ := h
      have ht' : accepts (g+q-p+Q.sum-P.sum) tail := by
        rw [List.sum_cons,List.sum_cons] at ht
        rwa [show g+q-p+Q.sum-P.sum=g+(q+Q.sum)-(p+P.sum) by omega]
      obtain ⟨w,pw,hw⟩ := ih Q _ h ht'
      refine ⟨p::q::w, ?_, ?_⟩
      · apply List.perm_iff_count.mpr
        intro v
        have hcnt := pw.count_eq v
        simp only [List.count_cons,List.count_append] at hcnt ⊢
        omega
      · refine ⟨fun _ => by omega,fun _ => by omega,?_⟩
        rwa [show q-(p-g) = g+q-p by omega]

/-- Consume a valid head backwards, from its terminal gap to the
    residual required by the given suffix. -/
private theorem backwardHead (P Q : List Int) (g : Int)
    (h : validPrefix g P Q) (tail : List Int)
    (ht : accepts g tail) (hp : tail ≠ [] → 0 < g) :
    ∃ w, w.Perm (P++Q++tail) ∧ accepts (g+Q.sum-P.sum) w := by
  induction P generalizing Q g tail with
  | nil =>
    cases Q with
    | nil => exact ⟨tail,List.Perm.refl _,by simpa using ht⟩
    | cons q Q => exact False.elim h
  | cons p P ih =>
    cases Q with
    | nil => exact False.elim h
    | cons q Q =>
      obtain ⟨hp',hq,h⟩ := h
      have ht' : accepts (g+q-p) (q::p::tail) := by
        refine ⟨fun _ => by omega,?_,?_⟩
        · intro hn; have hh := hp hn; omega
        · rwa [show p-(q-(g+q-p)) = g by omega]
      obtain ⟨w,pw,hw⟩ := ih Q _ h _ ht' (fun _ => hq)
      refine ⟨w, ?_, ?_⟩
      · apply List.perm_iff_count.mpr
        intro v
        have hcnt := pw.count_eq v
        simp only [List.count_cons,List.count_append] at hcnt ⊢
        omega
      · rw [List.sum_cons,List.sum_cons]
        rwa [show g+(q+Q.sum)-(p+P.sum) = g+q-p+Q.sum-P.sum by omega]

variable (g : Data)

/-- One signed packing supplies a legal head ending at exactly one.
    Prefix estimates follow the argument of UnaryWalls.wallFwd. -/
theorem packedHead (hp : g.pack) :
    ∃ y : List Int, y.Perm (g.work 1) ∧ y.sum = g.flat.sum + 1 ∧
      validPrefix 0 g.flat y := by
  obtain ⟨y,py,h⟩ := g.headOrder 1 hp
  have hy := py.length_eq.trans (g.wlen _)
  have hsum := psum py
  rw [g.wsum] at hsum
  refine ⟨y,py,by rw [g.fsum,hsum],?_⟩
  apply validOfBounds _ _ _ (by rw [g.flen,hy]) (by rw [g.fsum];omega)
  intro j hj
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

/-- Join any two packed Data records. They need not have the same core. -/
theorem joinPacked (d e : Data) (hd : d.pack) (he : e.pack) :
    orderable (d.walls ++ e.walls) := by
  obtain ⟨y,py,sy,hy⟩ := d.packedHead hd
  obtain ⟨z,pz,sz,hz⟩ := e.packedHead he
  obtain ⟨t,pt,ht⟩ := backwardHead _ _ 0 hz [] rfl (by simp)
  rw [show 0 + z.sum - e.flat.sum = 1 by omega] at ht
  have mid : accepts (0 + y.sum - d.flat.sum) (2::2::2::2::t) := by
    rw [show 0+y.sum-d.flat.sum = 1 by omega]
    simp [accepts,ht]
  obtain ⟨w,pw,hw⟩ := prependHead _ _ 0 hy _ mid
  refine ⟨w,pw.trans ?_,hw⟩
  apply List.perm_iff_count.mpr
  intro x
  have h1 := pt.count_eq x
  have h2 := py.count_eq x
  have h3 := pz.count_eq x
  simp only [walls,List.count_append,List.count_cons,List.count_nil] at h1 ⊢
  omega

/-- Page 8, sufficiency. The equal total inventory supplies both originals. -/
theorem doubledFwd (h : g.packedRows) : orderable (g.walls ++ g.walls) := by
  obtain ⟨d,e,db,eb,dn,en,p,hd,he⟩ := h
  obtain ⟨w,hp,hw⟩ := joinPacked d e hd he
  exact ⟨w,hp.trans ((g.jointInventory d e db eb dn en).mpr p),hw⟩

/-- Exact criterion on this encoding. No per-side multiplicity condition,
    auxiliary gadget or source-hardness premise occurs in the statement. -/
theorem doubledRowsIff :
    orderable (g.walls ++ g.walls) ↔ g.packedRows :=
  ⟨g.doubledBack,g.doubledFwd⟩

#print axioms packedHead
#print axioms joinPacked
#print axioms doubledFwd
#print axioms doubledRowsIff
end Unary.Data
