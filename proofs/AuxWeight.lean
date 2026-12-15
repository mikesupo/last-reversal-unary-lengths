import AuxValues
namespace Unary.Instance
open Item
variable (u : Instance)

/-- Multiplicity of x contributed by a positive label. Zero labels contribute nothing. -/
def hit (x z : Int) : Int := if z=x ∧ 0<z then 1 else 0
def weight (x : Int) : Item → Int
  | U z => 4 * hit x z
  | C i _ => -2 * hit x (u.z i)
  | V i _ => hit x (u.z i)

private theorem pairC (x : Int) (i j : Nat) (s t : Bool)
    (hi : i<u.r) (hj : j<u.r)
    (hc : u.tag i s + u.tag j t = 0)
    (hl : 8*x + 4*(u.b-u.z i) + 4*(u.b-u.z j) = 8*u.b) :
    j=i ∧ t=(!s) ∧ x=u.z i := by
  have h : u.tag j t = u.tag i (!s) := by
    have ht : u.tag i (!s) = -u.tag i s := by cases s <;> simp [tag]
    omega
  obtain ⟨he,hs⟩ := u.tagInj _ _ _ _ hj hi h
  subst j
  exact ⟨rfl,hs,by omega⟩

private theorem tripleWeight (a b c : Item) (ha : u.good a) (hb : u.good b) (hc : u.good c)
    (l : lead a + (lead b + (lead c + 0)) = 16)
    (t : u.code a + (u.code b + (u.code c + 0)) = 0)
    (r : u.low a + (u.low b + (u.low c + 0)) = 8*u.b)
    (x : Int) : u.weight x a + (u.weight x b + (u.weight x c + 0)) = 0 := by
  cases a <;> cases b <;> cases c <;> simp only [lead] at l <;> try omega
  all_goals simp only [code,low,good,weight] at ha hb hc t r ⊢
  case U.C.C a b sb c sc =>
    obtain ⟨he,_,hz⟩ := u.pairC a _ _ sb sc hb hc (by omega) (by omega)
    rw [he,hz];omega
  case C.U.C a sa b c sc =>
    obtain ⟨he,_,hz⟩ := u.pairC b _ _ sa sc ha hc (by omega) (by omega)
    rw [he,hz];omega
  case C.V.V a sa b sb c sc =>
    obtain ⟨e1,e2,_,_⟩ := u.tagsMatch _ _ _ sa sb sc ha hb hc (by omega)
    rw [e1,e2];omega
  case C.C.U a sa b sb c =>
    obtain ⟨he,_,hz⟩ := u.pairC c _ _ sa sb ha hb (by omega) (by omega)
    rw [he,hz];omega
  case V.C.V a sa b sb c sc =>
    obtain ⟨e1,e2,_,_⟩ := u.tagsMatch _ _ _ sb sa sc hb ha hc (by omega)
    rw [e1,e2];omega
  case V.V.C a sa b sb c sc =>
    obtain ⟨e1,e2,_,_⟩ := u.tagsMatch _ _ _ sc sa sb hc ha hb (by omega)
    rw [e1,e2];omega

private theorem liftU (a : Item) (ok : u.good a) (eq : lead a=4) :
    ∃ x, a=U x ∧ u.legal x := by
  cases a <;> simp [lead] at eq
  exact ⟨_,rfl,ok⟩

def certified (w : List Item) : Prop :=
  ∃ xs : List Int, triples u.b xs ∧
    ∀ x, (w.map (u.weight x)).sum = 4*(xs.count x:Int)

private theorem tripleHit (x a b c : Int) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    hit x a + hit x b + hit x c = ([a,b,c].count x:Int) := by
  simp only [hit,ha,hb,hc,and_true,List.count_cons,List.count_nil,beq_iff_eq]
  split <;> split <;> split <;> omega

private theorem quad (a b c d : Int) (ha : u.legal a) (hb : u.legal b)
    (hc : u.legal c) (hd : u.legal d) (hs : a+b+c+d=u.b) :
    u.certified [U a,U b,U c,U d] := by
  have := u.hb
  unfold legal at ha hb hc hd
  have dez (x : Int) : hit x 0=0 := by simp [hit]
  by_cases e : a=0
  · subst a
    refine ⟨[b,c,d],by simp [triples];omega,?_⟩
    intro x
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight,dez]
    have h := tripleHit x b c d (by omega) (by omega) (by omega)
    omega
  by_cases e' : b=0
  · subst b
    refine ⟨[a,c,d],by simp [triples];omega,?_⟩
    intro x
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight,dez]
    have h := tripleHit x a c d (by omega) (by omega) (by omega)
    omega
  by_cases e'' : c=0
  · subst c
    refine ⟨[a,b,d],by simp [triples];omega,?_⟩
    intro x
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight,dez]
    have h := tripleHit x a b d (by omega) (by omega) (by omega)
    omega
  have ed : d=0 := by omega
  subst d
  refine ⟨[a,b,c],by simp [triples];omega,?_⟩
  intro x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight,dez]
  have h := tripleHit x a b c (by omega) (by omega) (by omega)
  omega

/-- An exact group either contributes zero or outputs a legal source triple. -/
theorem certifyGroup (w : List Item) (ok : ∀ a ∈ w, u.good a)
    (hs : (w.map u.val).sum=u.B) : u.certified w := by
  obtain ⟨hl,l,t,r⟩ := u.fields w ok hs
  match w with
  | [a,b,c] =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at l t r
    refine ⟨[],by simp [triples],?_⟩
    intro x
    have h := u.tripleWeight a b c (ok _ (by simp)) (ok _ (by simp)) (ok _ (by simp)) l t r x
    simpa using h
  | [a,b,c,d] =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at l
    have la := leadRange a
    have lb := leadRange b
    have lc := leadRange c
    have ld := leadRange d
    obtain ⟨x,rfl,hx⟩ := u.liftU a (ok _ (by simp)) (by omega)
    obtain ⟨y,rfl,hy⟩ := u.liftU b (ok _ (by simp)) (by omega)
    obtain ⟨z,rfl,hz⟩ := u.liftU c (ok _ (by simp)) (by omega)
    obtain ⟨q,rfl,hq⟩ := u.liftU d (ok _ (by simp)) (by omega)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,low] at r
    exact u.quad _ _ _ _ hx hy hz hq (by omega)
  | [] | [_] | [_,_] | _::_::_::_::_::_ => simp at hl <;> omega

#print axioms certifyGroup

end Unary.Instance
