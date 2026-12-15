import AuxGroups
namespace Unary.Instance
open DoubledOrdering

variable (u : Instance)

def s : Nat := 13*u.m/2
theorem sp : 0 < u.s := by unfold s;have := u.hm;omega
theorem scaledSum (he : u.m%2=0) : u.A.sum = (u.s:Int)*u.B := by
  have n : 2*(u.s:Int) = 13*(u.m:Int) := by unfold s;omega
  have h := congrArg (fun t => t*u.B) n
  change 2*(u.s:Int)*u.B=13*(u.m:Int)*u.B at h
  rw [Int.mul_assoc, Int.mul_assoc 13] at h
  have := u.Atotal;omega

/-- Signed core of the once-encoded auxiliary inventory. -/
def aux (he : u.m%2=0) : Data where
  b := u.B
  core := u.A ++ List.replicate (u.s-1) (-u.B)
  hb := u.Bpos
  hn := by rw [List.length_append,u.Alen]; have := u.hm;omega
  ht := by
    have n : ((u.s-1:Nat):Int)=(u.s:Int)-1 := by have := u.sp;omega
    rw [cat,u.scaledSum he,rept,n,Int.mul_neg,Int.sub_mul,Int.one_mul];omega
  range := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact .inr (u.itemRange x h)
    · exact .inl (List.mem_replicate.mp h).2

theorem auxPositive (he : u.m%2=0) : (u.aux he).core.filter positive = u.A := by
  have hh : u.A.filter positive=u.A := List.filter_eq_self.mpr (by
    intro x hx;exact decide_eq_true (u.itemRange x hx).1)
  have no : (List.replicate (u.s-1) (-u.B)).filter positive=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have h := (List.mem_replicate.mp hx).2
    have := u.Bpos
    simp only [positive,decide_eq_true_eq];omega
  simp only [aux,List.filter_append,hh,no,List.append_nil]

def doubledAux (he : u.m%2=0) := (u.aux he).walls ++ (u.aux he).walls

theorem auxForward (he : u.m%2=0) (h : threePartition u.items u.b) :
    orderable (u.doubledAux he) := by
  obtain ⟨ts,us,ht,hu,lt,lu,ft,fu,perm⟩ := u.evenSplit he (u.allGroups h)
  have sp := u.sp
  unfold s at sp
  exact packingToRows (u.aux he) u.A u.s u.sp rfl ts us ht hu
    (by intro e;rw [e,List.length_nil] at lt;omega)
    (by intro e;rw [e,List.length_nil] at lu;omega)
    (by unfold s;omega) (by omega) perm

theorem auxReverse (he : u.m%2=0) (h : orderable (u.doubledAux he)) :
    threePartition u.items u.b := by
  have hp := rowsToPacking (u.aux he) ((u.aux he).doubledBack h)
  rw [u.auxPositive] at hp
  exact u.auxPackingToThreePartition hp

theorem evenIff (he : u.m%2=0) :
    threePartition u.items u.b ↔ orderable (u.doubledAux he) :=
  ⟨u.auxForward he,u.auxReverse he⟩

theorem auxN (he : u.m%2=0) : 2*(u.aux he).n=53*u.m := by
  simp only [Data.n,aux,List.length_append,u.Alen,List.length_replicate,s]
  have := u.hm
  omega
#print axioms auxForward
#print axioms auxReverse
#print axioms evenIff
end Unary.Instance
