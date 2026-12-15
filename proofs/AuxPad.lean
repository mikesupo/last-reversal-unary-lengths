import AuxEven
namespace Unary.Instance
variable (u : Instance)

theorem minTarget : 3 ≤ u.b := by
  have hn : u.items ≠ [] := by
    intro h; have l := u.len;rw [h,List.length_nil] at l;have := u.hm;omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  have := u.sizes x hx
  have := u.hb;omega

def shift := 1 - (u.b % 3)
def extras := [10*u.b+u.shift,10*u.b+u.shift,10*u.b-2*u.shift]
def times30 (x : Int) := 30*x
def scaled := u.items.map times30 ++ u.extras

theorem padRange (x : Int) (hx : x ∈ u.extras) :
    x%3=1 ∧ 30*u.b<4*x ∧ 2*x<30*u.b := by
  have := u.minTarget
  simp [extras,shift] at hx;omega

private theorem scaledTotal (l : List Int) : (l.map times30).sum=30*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,times30];omega

def plusOne : Instance where
  b := 30*u.b
  m := u.m+1
  items := u.scaled
  hb := by have := u.hb;omega
  hm := by omega
  len := by simp only [scaled,List.length_append,List.length_map,u.len,extras,List.length_cons,List.length_nil];omega
  total := by
    rw [scaled,cat,scaledTotal,u.total,Int.ofNat_succ,Int.add_mul,Int.one_mul,
        Int.mul_comm 30 u.b,← Int.mul_assoc (u.m:Int) u.b 30]
    simp only [extras,List.sum_cons,List.sum_nil]
    omega
  sizes := by
    intro x hx
    rcases List.mem_append.mp hx with hm|hm
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      have := u.sizes y hy
      unfold times30;omega
    · exact (u.padRange x hm).2

private theorem scaleTriples (b : Int) (w : List Int) (h : triples b w) :
    triples (30*b) (w.map times30) := by
  match w with
  | [] => simp [triples]
  | [_] | [_,_] => simp [triples] at h
  | x::y::z::w =>
    rw [triples] at h
    rw [List.map_cons,List.map_cons,List.map_cons,triples]
    exact ⟨by unfold times30;omega,scaleTriples b w h.2⟩

def oldPart (w : List Int) : List Int :=
  (w.filter (fun x => decide (x%30=0))).map (fun x => x/30)

private theorem undo (b : Int) (w : List Int)
    (tags : ∀ x ∈ w, x%30=0 ∨ x%3=1)
    (h : triples (30*b) w) : triples b (oldPart w) := by
  match w with
  | [] => simp [oldPart,triples]
  | [_] | [_,_] => simp [triples] at h
  | x::y::z::w =>
    rw [triples] at h
    have hx := tags x (by simp)
    have hy := tags y (by simp)
    have hz := tags z (by simp)
    have ih := undo b w (fun a ha => tags a (by simp [ha])) h.2
    by_cases eq : x%30=0
    · have ey : y%30=0 := by omega
      have ez : z%30=0 := by omega
      simp only [oldPart,List.filter_cons,decide_eq_true_eq,if_pos eq,if_pos ey,
        if_pos ez,List.map_cons,triples]
      exact ⟨by omega,ih⟩
    · have ey : ¬ y%30=0 := by omega
      have ez : ¬ z%30=0 := by omega
      simp only [oldPart,List.filter_cons,decide_eq_true_eq,if_neg eq,if_neg ey,if_neg ez]
      exact ih

theorem plusOneIff : threePartition u.items u.b ↔
    threePartition u.plusOne.items u.plusOne.b := by
  change threePartition u.items u.b ↔ threePartition u.scaled (30*u.b)
  constructor
  · rintro ⟨w,p,h⟩
    refine ⟨w.map times30 ++ u.extras,(p.map times30).append_right _,
      triplesCat _ _ _ (scaleTriples _ _ h) ?_⟩
    simp [extras,triples];omega
  · rintro ⟨w,p,h⟩
    have tags (x : Int) (hx : x ∈ w) : x%30=0 ∨ x%3=1 := by
      rcases List.mem_append.mp (p.mem_iff.mp hx) with hm|hm
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
        unfold times30;omega
      · exact .inr (u.padRange _ hm).1
    refine ⟨oldPart w,?_,undo _ _ tags h⟩
    have keep : (u.items.map times30).filter (fun x => decide (x%30=0))=u.items.map times30 := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      apply decide_eq_true;unfold times30;omega
    have drop : u.extras.filter (fun x => decide (x%30=0))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have := (u.padRange x hx).1
      simp only [decide_eq_true_eq];omega
    have q := (p.filter (fun x => decide (x%30=0))).map (fun x => x/30)
    rw [scaled,List.filter_append,keep,drop,List.append_nil,List.map_map] at q
    have fn : (fun x : Int => x/30) ∘ times30 = id := by
      funext x; simp [Function.comp_def,times30]
    rw [fn,List.map_id] at q
    exact q

def padded : Instance := if u.m%2=0 then u else u.plusOne

theorem paddedEven : u.padded.m%2=0 := by
  unfold padded
  split
  · assumption
  · change (u.m+1)%2=0;omega

theorem padEvenIff : threePartition u.items u.b ↔
    threePartition u.padded.items u.padded.b := by
  unfold padded
  split
  · exact Iff.rfl
  · exact u.plusOneIff
#print axioms plusOneIff
#print axioms padEvenIff
end Unary.Instance
