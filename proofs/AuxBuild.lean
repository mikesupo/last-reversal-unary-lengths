import AuxDecode
namespace Unary.Instance
open Item
variable (u : Instance)

def uv (x : Int) := u.val (U x)
def forced (i : Nat) : List (List Int) :=
  [[u.val (V i true), u.val (V i true), u.val (C i true)],
   [u.val (V i false), u.val (V i false), u.val (C i false)],
   [u.uv (u.z i), u.val (C i true), u.val (C i false)]]
def fixedGroups := u.idx.flatMap u.forced
def remaining := u.labels.map u.uv

theorem us (x : Int) : u.uv x=4*u.M+8*x := by
  simp only [uv,val,lead,low,code,Int.mul_zero]
  omega
theorem vv (i : Nat) (s : Bool) :
    2*u.val (V i s) + u.val (C i s) = u.B := by
  simp only [val,lead,code,low,B,Int.mul_neg]
  rw [Int.mul_comm 2 (u.tag i s),← Int.mul_assoc]
  omega
theorem cc (i : Nat) :
    u.uv (u.z i) + u.val (C i true) + u.val (C i false) = u.B := by
  rw [u.us]
  simp only [val,lead,code,tag,if_true,Bool.false_eq_true,if_false,low,B,Int.mul_neg]
  omega

theorem fixedOK : groups u.B u.fixedGroups ∧ ∀ t ∈ u.fixedGroups,t.length=3 := by
  have aux : ∀ t ∈ u.fixedGroups,
      (t.sum=u.B ∧ ∀ x ∈ t, 0<x) ∧ t.length=3 := by
    intro t ht
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ht
    have hp (x : Item) (hx : x ∈ u.site i) : 0 < u.val x :=
      (u.itemBounds _ (u.allGood x (List.mem_flatMap.mpr ⟨i,hi,hx⟩))).2.2.1
    have hv1 := hp (V i true) (by simp [site])
    have hv2 := hp (V i false) (by simp [site])
    have hc1 := hp (C i true) (by simp [site])
    have hc2 := hp (C i false) (by simp [site])
    have hu : 0 < u.uv (u.z i) := hp (U (u.z i)) (by simp [site])
    have h1 := u.vv i true
    have h2 := u.vv i false
    have h3 := u.cc i
    simp only [forced,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      simp only [List.sum_cons,List.sum_nil,List.mem_cons,List.not_mem_nil,
        List.length_cons,List.length_nil] <;>
      refine ⟨⟨by omega,?_⟩,True.intro⟩ <;> intro x hx <;> simp at hx <;> omega
  exact ⟨fun t ht => (aux _ ht).1, fun t ht => (aux _ ht).2⟩

private theorem siteLens (is : List Nat) :
    (is.flatMap u.site).length=5*is.length ∧
    (is.flatMap u.forced).length=3*is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,site,forced,List.length_cons,List.length_nil]
    omega
theorem Alen : u.A.length=20*u.m := by
  have h := u.siteLens u.idx
  rw [idx,List.length_range,r] at h
  rw [A,List.length_map,allItems,idx,r];omega
theorem fixedLen : u.fixedGroups.length=12*u.m := by
  have h := u.siteLens u.idx
  rw [idx,List.length_range,r] at h
  rw [fixedGroups,idx,r];omega

private theorem siteBalance (is : List Nat) (x : Int) :
    (is.flatMap u.forced).flatten.count x + ((is.map u.z).map u.uv).count x =
      2 * ((is.flatMap u.site).map u.val).count x := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.flatten_append,List.map_append,List.count_append]
    simp only [forced,site,uv,List.flatten_cons,List.flatten_nil,List.map_cons,List.map_nil,
        List.count_append,List.count_cons,List.count_nil] at ih ⊢
    omega

theorem splitInventory :
    (u.fixedGroups.flatten ++ u.remaining).Perm (u.A++u.A) := by
  apply List.perm_iff_count.mpr
  intro x
  have h := u.siteBalance u.idx x
  rw [u.labelMap] at h
  rw [List.count_append,List.count_append,remaining,fixedGroups,A,allItems]
  omega

private theorem sumU (l : List Int) :
    (l.map u.uv).sum=(l.length:Int)*(4*u.M)+8*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih,u.us,List.length_cons,Int.ofNat_succ,Int.add_mul,
        Int.one_mul,List.sum_cons];omega

theorem remainingTotal : u.remaining.sum=(u.m:Int)*u.B := by
  have sl : u.labels.sum=(u.m:Int)*u.b := by
    rw [labels,cat,u.total,rept,Int.mul_zero,Int.add_zero]
  rw [remaining,u.sumU,sl,u.llen,r,Int.natCast_mul,B,Int.mul_add]
  have he : (((4:Nat):Int) * u.m) * (4*u.M) = 16*((u.m:Int)*u.M) := by
    rw [Int.mul_comm 4 u.M,← Int.mul_assoc,Int.mul_assoc ((4:Nat):Int)]
    omega
  rw [he,Int.mul_comm 16 u.M,Int.mul_comm 8 u.b,← Int.mul_assoc (u.m:Int) u.M 16,
      ← Int.mul_assoc (u.m:Int) u.b 8]
  omega
theorem Atotal : 2*u.A.sum=13*((u.m:Int)*u.B) := by
  have h := psum u.splitInventory
  rw [cat,cat,groupSum _ _ u.fixedOK.1,u.fixedLen,u.remainingTotal,
    Int.natCast_mul,Int.mul_assoc] at h
  omega
#print axioms splitInventory
#print axioms Atotal
end Unary.Instance
