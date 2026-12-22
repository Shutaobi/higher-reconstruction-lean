import HigherReconstruction.PeifferCountField
import HigherReconstruction.HHBlockField
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.Basic

/-! A simultaneous embedding for the *one* countable field of
definition. Only algebraic closedness and uncountability are needed
on the analytic target. No embedding of the original field is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Sequential
open Polynomial
open scoped Classical
universe u v w
variable {S : Type u} {L : Type v} {K : Type w} [Field S] [Field L] [Field K]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 4800

def sums (S : Type u) [Field S] : ℕ → Set S[X]
  | 0 => Set.range fun p : ℕ × S => monomial p.1 p.2
  | n + 1 => sums S n ∪ Set.image2 (· + ·) (sums S n) (sums S n)

theorem count_polynomials [Countable S] : Countable S[X] := by
  have ct (n : ℕ) : (sums S n).Countable := by
    induction n with
    | zero => exact Set.countable_range _
    | succ n ih => exact ih.union (ih.image2 ih _)
  have mono : Monotone (sums S) := monotone_nat_of_le_succ (fun _ _ h => Or.inl h)
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion ct).mono ?_
  intro p h; clear h
  apply Set.mem_iUnion.mpr
  induction p using Polynomial.induction_on' with
  | monomial n x => exact ⟨0,⟨(n,x),rfl⟩⟩
  | add p q hp hq =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    exact ⟨max i j + 1,Or.inr ⟨p,mono (le_max_left i j) hi,q,mono (le_max_right i j) hj,rfl⟩⟩

theorem avoids [Countable S] [Uncountable K] (g : S →+* K) :
    ∃ y : K, ∀ p : S[X], p.eval₂ g y = 0 → p = 0 := by
  letI : Countable S[X] := count_polynomials
  let rootsOf (p : S[X]) := ((p.map g).roots.toFinset : Set K)
  have small : (⋃ p, rootsOf p).Countable :=
    Set.countable_iUnion (fun p => (Finset.finite_toSet _).countable)
  by_contra! bad
  apply Set.not_countable_univ (α:=K)
  refine small.mono ?_
  intro y _
  obtain ⟨p,hp,ne⟩ := bad y
  refine Set.mem_iUnion.mpr ⟨p,Multiset.mem_toFinset.mpr ?_⟩
  apply (mem_roots ((Polynomial.map_ne_zero_iff g.injective).mpr ne)).mpr
  rwa [eval₂_eq_eval_map] at hp

theorem least (f : S →+* L) (x : L)
    (h : ∃ p : S[X], p ≠ 0 ∧ p.eval₂ f x = 0) :
    ∃ p : S[X], p.Monic ∧ p.eval₂ f x = 0 ∧ p.natDegree ≠ 0 ∧
      ∀ q : S[X], q.eval₂ f x = 0 → p ∣ q := by
  have ex : ∃ d : ℕ, ∃ p : S[X], p ≠ 0 ∧ p.eval₂ f x = 0 ∧ p.natDegree = d := by
    obtain ⟨p,ne,r⟩ := h
    exact ⟨_,p,ne,r,rfl⟩
  obtain ⟨b,nb,hb,db⟩ := Nat.find_spec ex
  let p := C (b.leadingCoeff)⁻¹ * b
  have mon : p.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr nb))
  have root : p.eval₂ f x = 0 := by unfold p; rw [eval₂_mul,hb,mul_zero]
  have ne : p ≠ 1 := by
    intro q
    rw [q,eval₂_one] at root
    exact one_ne_zero root
  refine ⟨p,mon,root,fun e => ne (eq_one_of_monic_natDegree_zero mon e),?_⟩
  intro q hq
  apply (modByMonic_eq_zero_iff_dvd mon).mp
  by_contra nz
  have lt := (natDegree_modByMonic_lt q mon ne).trans_le
    ((natDegree_C_mul_le _ b).trans db.le)
  exact Nat.find_min ex lt ⟨_,nz,(eval₂_modByMonic_eq_self_of_root mon root).trans hq,rfl⟩

theorem same_relation [Countable S] [Uncountable K]
    (roots : HHPrimitive.Block.RootCondition K) (f : S →+* L) (g : S →+* K) (x : L) :
    ∃ y : K, ∀ p : S[X], p.eval₂ f x = 0 ↔ p.eval₂ g y = 0 := by
  by_cases h : ∃ p : S[X], p ≠ 0 ∧ p.eval₂ f x = 0
  · obtain ⟨p,mp,hp,dp,divp⟩ := least f x h
    obtain ⟨y,hy⟩ := roots (p.map g) (by rwa [mp.natDegree_map])
    have ey : p.eval₂ g y = 0 := by rw [eval₂_eq_eval_map];exact hy
    obtain ⟨q,mq,hq,dq,divq⟩ := least g y ⟨p,mp.ne_zero,ey⟩
    have qx : q.eval₂ f x = 0 := by
      obtain ⟨r,hr⟩ := divq p ey
      have rn : r ≠ 0 := fun e => mp.ne_zero (by rw [hr,e,mul_zero])
      have degree : p.natDegree = q.natDegree + r.natDegree :=
        (congrArg natDegree hr).trans (natDegree_mul mq.ne_zero rn)
      rw [hr,eval₂_mul] at hp
      rcases mul_eq_zero.mp hp with qx | rx
      · exact qx
      have le := natDegree_le_of_dvd (divp r rx) rn
      omega
    refine ⟨y,fun t => ⟨?_,?_⟩⟩
    · intro eq
      obtain ⟨r,rfl⟩ := divp t eq
      rw [eval₂_mul,ey,zero_mul]
    · intro eq
      obtain ⟨r,rfl⟩ := divq t eq
      rw [eval₂_mul,qx,zero_mul]
  · obtain ⟨y,hy⟩ := avoids g
    refine ⟨y,fun p => ⟨?_,?_⟩⟩
    · intro r
      have z : p = 0 := Classical.byContradiction fun ne => h ⟨p,ne,r⟩
      rw [z,eval₂_zero]
    · intro r
      rw [hy p r,eval₂_zero]

#print axioms count_polynomials
#print axioms avoids
#print axioms least
#print axioms same_relation

/-- Partial field embedding, treated as a graph so increasing stages
are joined without any dependent transports. -/
structure Graph (L : Type v) (K : Type w) [Field L] [Field K] where
  rel : L → K → Prop
  single : ∀ {x y z}, rel x y → rel x z → y = z
  zero : rel 0 0
  one : rel 1 1
  neg : ∀ {x y}, rel x y → rel (-x) (-y)
  inv : ∀ {x y}, rel x y → rel x⁻¹ y⁻¹
  plus : ∀ {x y a b}, rel x y → rel a b → rel (x + a) (y + b)
  times : ∀ {x y a b}, rel x y → rel a b → rel (x * a) (y * b)

namespace Graph
variable (G : Graph L K)

def domain : Subfield L where
  carrier := {x | ∃ y, G.rel x y}
  zero_mem' := ⟨_,G.zero⟩
  one_mem' := ⟨_,G.one⟩
  neg_mem' := by rintro _ ⟨_,a⟩; exact ⟨_,G.neg a⟩
  inv_mem' := by rintro _ ⟨_,a⟩; exact ⟨_,G.inv a⟩
  add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_,G.plus a b⟩
  mul_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_,G.times a b⟩

def value (x : G.domain) : K := Classical.choose (show ∃ y, G.rel x.val y from x.property)
theorem paired (x : G.domain) : G.rel x.val (G.value x) :=
  Classical.choose_spec (show ∃ y, G.rel x.val y from x.property)

def partialMap : G.domain →+* K where
  toFun := G.value
  map_zero' := G.single (G.paired 0) G.zero
  map_one' := G.single (G.paired 1) G.one
  map_add' x y := G.single (G.paired (x+y)) (G.plus (G.paired x) (G.paired y))
  map_mul' x y := G.single (G.paired (x*y)) (G.times (G.paired x) (G.paired y))

variable {A : Type u} [CommRing A] (f : A →+* L) (g : A →+* K)
    (eq : ∀ p, f p = 0 ↔ g p = 0)

def fractions (eq : ∀ p, f p = 0 ↔ g p = 0) : Graph L K where
  rel x y := ∃ p q, f q ≠ 0 ∧ f p / f q = x ∧ g p / g q = y
  single := by
    rintro _ _ _ ⟨p,q,hq,rfl,rfl⟩ ⟨r,s,hs,e,rfl⟩
    apply (div_eq_div_iff ((eq q).not.mp hq) ((eq s).not.mp hs)).mpr
    rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub,← eq,map_sub,map_mul,map_mul,sub_eq_zero]
    exact (div_eq_div_iff hq hs).mp e.symm
  zero := ⟨0,1,by simp,by simp,by simp⟩
  one := ⟨1,1,by simp,by simp,by simp⟩
  neg := by
    rintro _ _ ⟨p,q,hq,rfl,rfl⟩
    exact ⟨-p,q,hq,by rw [map_neg,neg_div],by rw [map_neg,neg_div]⟩
  inv := by
    rintro _ _ ⟨p,q,hq,rfl,rfl⟩
    by_cases h : f p = 0
    · exact ⟨0,1,by simp,by simp [h],by simp [(eq p).mp h]⟩
    · exact ⟨q,p,h,by rw [inv_div],by rw [inv_div]⟩
  plus := by
    rintro _ _ _ _ ⟨p,q,hq,rfl,rfl⟩ ⟨r,s,hs,rfl,rfl⟩
    refine ⟨p*s+q*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hq hs]
    · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ ((eq q).not.mp hq) ((eq s).not.mp hs)]
  times := by
    rintro _ _ _ _ ⟨p,q,hq,rfl,rfl⟩ ⟨r,s,hs,rfl,rfl⟩
    refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩ <;>
      rw [map_mul,map_mul,div_mul_div_comm]

theorem whole (eq : ∀ p, f p = 0 ↔ g p = 0) (p : A) : (fractions f g eq).rel (f p) (g p) :=
  ⟨p,1,by simp,by simp,by simp⟩

variable [Countable L] [Uncountable K] (roots : HHPrimitive.Block.RootCondition K)
include roots in
theorem extend (x : L) :
    ∃ H : Graph L K, (∀ a b, G.rel a b → H.rel a b) ∧ ∃ y, H.rel x y := by
  obtain ⟨y,z⟩ := same_relation roots G.domain.subtype G.partialMap x
  let a := eval₂RingHom G.domain.subtype x
  let b := eval₂RingHom G.partialMap y
  have eq : ∀ p, a p = 0 ↔ b p = 0 := z
  refine ⟨fractions a b eq,?_,y,?_⟩
  · intro u v q
    let t : G.domain := ⟨u,v,q⟩
    have e : G.partialMap t = v := G.single (G.paired t) q
    have w := whole a b eq (C t)
    change (fractions a b eq).rel (eval₂ G.domain.subtype x (C t)) (eval₂ G.partialMap y (C t)) at w
    rw [eval₂_C,eval₂_C,e] at w
    exact w
  · have w := whole a b eq X
    change (fractions a b eq).rel (eval₂ G.domain.subtype x X) (eval₂ G.partialMap y X) at w
    rwa [eval₂_X,eval₂_X] at w

#print axioms fractions
#print axioms extend
end Graph

variable [CharZero L] [CharZero K]

def seed (L : Type v) (K : Type w) [Field L] [Field K] [CharZero L] [CharZero K] :
    Graph L K :=
  Graph.fractions (Int.castRingHom L) (Int.castRingHom K) (by intro i; simp)

variable [Countable L] [Uncountable K] (roots : HHPrimitive.Block.RootCondition K)

def stages (roots : HHPrimitive.Block.RootCondition K) (a : ℕ → L) : ℕ → Graph L K
  | 0 => seed L K
  | n+1 => ((stages roots a n).extend roots (a n)).choose

include roots in
theorem build : Nonempty (L →+* K) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat L
  let G := stages roots a
  have keep (x y) : Monotone (fun n => (G n).rel x y) := by
    apply monotone_nat_of_le_succ
    intro n
    exact ((G n).extend roots (a n)).choose_spec.1 x y
  have all (x : L) : ∃ y n, (G n).rel x y := by
    obtain ⟨i,rfl⟩ := ha x
    obtain ⟨y,hy⟩ := ((G i).extend roots (a i)).choose_spec.2
    exact ⟨y,i+1,hy⟩
  choose e i he using all
  have same {n x y} (h : (G n).rel x y) : e x = y :=
    (G (max (i x) n)).single
      (keep x (e x) (le_max_left (i x) n) (he x))
      (keep x y (le_max_right (i x) n) h)
  refine ⟨{ toFun := e
            map_zero' := same (G 0).zero
            map_one' := same (G 0).one
            map_add' := ?_
            map_mul' := ?_ }⟩
  · intro x y
    exact same ((G (max (i x) (i y))).times
      (keep x (e x) (le_max_left (i x) (i y)) (he x))
      (keep y (e y) (le_max_right (i x) (i y)) (he y)))
  · intro x y
    exact same ((G (max (i x) (i y))).plus
      (keep x (e x) (le_max_left (i x) (i y)) (he x))
      (keep y (e y) (le_max_right (i x) (i y)) (he y)))

omit [Countable L] in
theorem universal (roots : HHPrimitive.Block.RootCondition K) : Universal L K := by
  intro A h
  letI := h
  exact build roots

#print axioms seed
#print axioms stages
#print axioms build
#print axioms universal
end HigherReconstruction.ContactDescent.Small.Sequential
end

