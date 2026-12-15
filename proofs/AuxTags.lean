/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
The paper numbers indices 1 to r. A Lean index i is numbered i+1 on paper.
-/
import PackRows
namespace Unary.Instance
variable (u : Instance)

def labels := u.items ++ List.replicate u.m (0:Int)
def r := 4*u.m
def idx := List.range u.r
def z (i : Nat) := (u.labels[i]?).getD 0
def legal (x : Int) := x = 0 ∨ u.b < 4*x ∧ 2*x < u.b
theorem llen : u.labels.length = u.r := by
  rw [labels,List.length_append,List.length_replicate,u.len,r];omega
theorem labelMap : u.idx.map u.z = u.labels := by
  apply List.ext_getElem (by simp [idx,u.llen])
  intro i h h'
  simp only [idx,List.getElem_map,List.getElem_range,z,List.getElem?_eq_getElem h']
  rfl
theorem zlegal (i : Nat) (hi : i<u.r) : u.legal (u.z i) := by
  have hl : u.z i ∈ u.labels := by
    rw [← u.labelMap]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rcases List.mem_append.mp hl with h|h
  · exact .inr (u.sizes _ h)
  · exact .inl (List.mem_replicate.mp h).2

def R : Int := u.r
def D2 := u.R*u.R
def D3 := u.D2*u.R
def F (i : Nat) := 10*u.D3 + 4*(u.D2*((i:Int)+1)) + ((i:Int)+1)*((i:Int)+1)
def top := 14*u.D3 + u.D2
def tag (i : Nat) (s : Bool) : Int := if s then u.F i else -u.F i
def J := 100*(u.b+1)
def M := 100*(u.J*u.top)
def B := 16*u.M + 8*u.b
theorem Rp : 4 ≤ u.R := by unfold R r; have := u.hm;omega
theorem d2p : 0 < u.D2 :=
  Int.mul_pos (by have := u.Rp;omega) (by have := u.Rp;omega)
theorem d3p : u.D2 < u.D3 := by
  have h := Int.mul_lt_mul_of_pos_left (show (1:Int)<u.R by have := u.Rp;omega) u.d2p
  rw [Int.mul_one] at h
  exact h
theorem jpos : 0 < u.J := by unfold J;have := u.hb;omega
theorem topPos : 1 ≤ u.top := by unfold top;have := u.d2p;have := u.d3p;omega
theorem scaleM : 100*u.J ≤ u.M := by
  have h := Int.mul_le_mul_of_nonneg_left u.topPos (show 0≤u.J by have := u.jpos;omega)
  rw [Int.mul_one] at h
  unfold M;omega
theorem Bpos : 0 < u.B := by
  have := u.scaleM;have := u.jpos;have := u.hb;unfold B;omega

theorem fb (i : Nat) (hi : i<u.r) : 10*u.D3 < u.F i ∧ u.F i ≤ u.top := by
  let x := (i:Int)+1
  have xh : x ≤ u.R := by unfold x R;omega
  have xp : 0 < x := by unfold x;omega
  have a := Int.mul_le_mul_of_nonneg_left xh (show 0 ≤ u.D2 by have := u.d2p;omega)
  have c := Int.mul_pos u.d2p xp
  have d := Int.mul_pos xp xp
  have e := Int.mul_le_mul_of_nonneg_left xh (show 0≤x by omega)
  have f := Int.mul_le_mul_of_nonneg_right xh (show 0≤u.R by omega)
  change 10*u.D3 < 10*u.D3+4*(u.D2*x)+x*x ∧ 10*u.D3+4*(u.D2*x)+x*x ≤ 14*u.D3+u.D2
  have h : x*x ≤ u.D2 := Int.le_trans e f
  change u.D2*x ≤ u.D3 at a
  omega

private theorem fmono (i j : Nat) (h : i<j) : u.F i < u.F j := by
  have hi : 0 < (i:Int)+1 := by omega
  have hj : 0 < (j:Int)+1 := by omega
  have hij : (i:Int)+1 < (j:Int)+1 := by omega
  have a := Int.mul_lt_mul_of_pos_left hij u.d2p
  have b := Int.mul_lt_mul_of_pos_left hij hi
  have c := Int.mul_lt_mul_of_pos_right hij hj
  unfold F;omega

theorem tagInj (i j : Nat) (s t : Bool) (hi : i < u.r) (hj : j < u.r)
    (h : u.tag i s = u.tag j t) : i=j ∧ s=t := by
  have a := u.fb i hi
  have b := u.fb j hj
  have := u.d2p;have := u.d3p
  have eq : u.F i = u.F j ∧ s=t := by
    cases s <;> cases t <;> simp [tag] at h ⊢ <;> omega
  by_cases e : i=j
  · exact ⟨e,eq.2⟩
  rcases Nat.lt_or_gt_of_ne e with h|h
  · have := u.fmono i j h;omega
  · have := u.fmono j i h;omega

private theorem squareBound (i : Nat) (hi : i < u.r) :
    0 < ((i:Int)+1)*((i:Int)+1) ∧ ((i:Int)+1)*((i:Int)+1) ≤ u.D2 := by
  have h : (i:Int)+1 ≤ u.R := by unfold R;omega
  exact ⟨Int.mul_pos (by omega) (by omega),
    Int.le_trans (Int.mul_le_mul_of_nonneg_left h (by omega : 0≤(i:Int)+1))
      (Int.mul_le_mul_of_nonneg_right h (by omega : 0≤u.R))⟩

private theorem noMidpoint (i j k : Nat) (hi : i < u.r) (hj : j < u.r) (hk : k < u.r)
    (h : u.F j + u.F k = 2 * u.F i) : j=i ∧ k=i := by
  let x := (i:Int)+1
  let y := (j:Int)+1
  let z' := (k:Int)+1
  have hx : 0 < x*x ∧ x*x ≤ u.D2 := u.squareBound _ hi
  have hy : 0 < y*y ∧ y*y ≤ u.D2 := u.squareBound _ hj
  have hz : 0 < z'*z' ∧ z'*z' ≤ u.D2 := u.squareBound _ hk
  change (10*u.D3+4*(u.D2*y)+y*y)+(10*u.D3+4*(u.D2*z')+z'*z') =
    2*(10*u.D3+4*(u.D2*x)+x*x) at h
  have lin : y+z'=x+x := by
    by_cases h1 : y+z'<x+x
    · have hh := Int.mul_le_mul_of_nonneg_left (show y+z'+1 ≤ x+x by omega)
        (show 0 ≤ u.D2 by omega)
      simp only [Int.mul_add,Int.mul_one] at hh
      omega
    by_cases h2 : x+x<y+z'
    · have hh := Int.mul_le_mul_of_nonneg_left (show x+x+1 ≤ y+z' by omega)
        (show 0 ≤ u.D2 by omega)
      simp only [Int.mul_add,Int.mul_one] at hh
      omega
    omega
  have h1 := congrArg (fun a => u.D2*a) lin
  have h2 := congrArg (fun a => y*a) lin
  have h3 := congrArg (fun a => z'*a) lin
  have h4 := congrArg (fun a => x*a) lin
  simp only [Int.mul_add] at h1 h2 h3 h4
  rw [Int.mul_comm z' y,Int.mul_comm z' x] at h3
  rw [Int.mul_comm y x] at h2
  have sq : (y-z')*(y-z')=0 := by
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm z' y]
    omega
  have eql : y=z' := by
    by_cases l : y<z'
    · have ht := Int.mul_pos (show 0<z'-y by omega) (show 0<z'-y by omega)
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at ht sq
      omega
    by_cases r : z'<y
    · have ht := Int.mul_pos (show 0<y-z' by omega) (show 0<y-z' by omega)
      omega
    omega
  unfold x y z' at lin
  unfold y z' at eql
  omega

theorem tagsMatch (i j k : Nat) (s t v : Bool)
    (hi : i < u.r) (hj : j < u.r) (hk : k < u.r)
    (h : u.tag j t + u.tag k v = 2 * u.tag i s) : j=i ∧ k=i ∧ t=s ∧ v=s := by
  have a := u.fb i hi
  have b := u.fb j hj
  have c := u.fb k hk
  have := u.d2p;have := u.d3p
  have bound : u.top < 15*u.D3 := by unfold top;omega
  have eq : u.F j + u.F k = 2*u.F i ∧ t=s ∧ v=s := by
    cases s <;> cases t <;> cases v <;> simp [tag] at h ⊢ <;> omega
  have hh := u.noMidpoint _ _ _ hi hj hk eq.1
  exact ⟨hh.1,hh.2,eq.2⟩
#print axioms tagsMatch
end Unary.Instance
