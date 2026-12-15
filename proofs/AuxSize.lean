/-
S.A.I.L. | Michael S. Moniz | 14 December 2026
An explicit polynomial majorant in the ORIGINAL parameters, including padding.
This counts unary marks only. Computational complexity is stated in the paper.
-/
import AuxReduction
namespace Unary.Instance

private theorem prod (x y X Y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x≤X) (k : y≤Y) : x*y ≤ X*Y :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right h hy)
    (Int.mul_le_mul_of_nonneg_left k (by omega))

def capTop (r : Int) := 14*(r*r*r)+r*r
def capB (m b : Int) := 16*(100*((3000*(b+1))*capTop (8*m)))+240*b
def capX (m b : Int) := (30*(53*m))*capB m b + (10*(53*m)+2)
def capMarks (m b : Int) := 4*((53*m)*capX m b)+10

variable (u : Instance)

private theorem topBound : u.padded.top ≤ capTop (8*(u.m:Int)) := by
  have pp := u.scalePadded
  have pm := u.hm
  have hr : u.padded.R ≤ 8*(u.m:Int) := by unfold R r;omega
  have hp := u.padded.Rp
  have h2 : u.padded.D2 ≤ (8*(u.m:Int))*(8*(u.m:Int)) :=
    prod _ _ _ _ (by omega) (by omega) hr hr
  have h3 : u.padded.D3 ≤ (8*(u.m:Int))*(8*(u.m:Int))*(8*(u.m:Int)) :=
    prod _ _ _ _ (by have := u.padded.d2p;omega) (by omega) h2 hr
  unfold top capTop
  omega

private theorem Bbound : u.padded.B ≤ capB u.m u.b := by
  have pp := u.scalePadded
  have hj : u.padded.J ≤ 3000*(u.b+1) := by unfold J;omega
  have h := prod _ _ _ _ (by have := u.padded.jpos;omega)
    (by have := u.padded.topPos;omega) hj u.topBound
  unfold B M capB
  omega

theorem unaryBound :
    u.doubledOutput.length ≤ 106*(u.m+1)+4 ∧
    u.doubledOutput.sum ≤ capMarks u.m u.b := by
  obtain ⟨hl,_,hs⟩ := u.doubledSize
  have pp := u.scalePadded
  have hn : (u.rowData.n:Int) ≤ 53*(u.m:Int) := by
    have n : 2*u.rowData.n = 53*u.padded.m := u.padded.auxN _
    have := u.hm
    omega
  have hd : u.rowData.D ≤ 30*(53*(u.m:Int)) := by unfold Data.D;omega
  have hb : u.rowData.b ≤ capB u.m u.b := u.Bbound
  have hx : u.rowData.X ≤ capX u.m u.b := by
    have p := prod _ _ _ _ (by have := u.rowData.dp;omega)
      (by have := u.rowData.hb;omega) hd hb
    unfold Data.X Data.H capX
    omega
  have hy := prod _ _ _ _ (by omega) (by have := u.rowData.big;omega) hn hx
  unfold capMarks
  omega
#print axioms unaryBound
end Unary.Instance
