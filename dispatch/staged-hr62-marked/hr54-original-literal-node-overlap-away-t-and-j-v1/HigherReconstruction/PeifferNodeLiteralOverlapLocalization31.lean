import HigherReconstruction.PeifferNodeAtlas
import Mathlib.RingTheory.Localization.Away.Basic

/-! The fixed Laurent overlap is the localization of each actual
node chart, with its original denominator T or J. No circle of
chart identifications or new ambient ring is used. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

section Clear
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem literalAway_of_oldDenominators31 (a : A)
    (injective : Function.Injective (algebraMap A B))
    (unit : IsUnit (algebraMap A B a))
    (clear : ∀ z : B, ∃ n : ℕ, ∃ b : A, z * (algebraMap A B a)^n = algebraMap A B b) :
    IsLocalization.Away a B := by
  apply (IsLocalization.isLocalization_iff (M := Submonoid.powers a) (S := B)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s.property
    rw [← hn, map_pow]
    exact unit.pow n
  · intro z
    obtain ⟨n,b,hb⟩ := clear z
    refine ⟨(b,⟨a^n,⟨n,rfl⟩⟩),?_⟩
    simpa only [map_pow] using hb
  · intro x y h
    obtain rfl := injective h
    exact ⟨1,rfl⟩
end Clear

variable (k : Type u) [Field k]

def literalNodeTInU31 : ↥(chartU k) :=
  ⟨T k, by
    rw [first_chart]
    exact (le_sup_right : Algebra.adjoin k ({T k} : Set (Laurent k)) ≤ attach k (T k))
      (Algebra.subset_adjoin (Set.mem_singleton (T k)))⟩

def literalNodeJInW31 : ↥(chartW k) :=
  ⟨J k, by
    rw [second_chart]
    exact (le_sup_right : Algebra.adjoin k ({J k} : Set (Laurent k)) ≤ attach k (J k))
      (Algebra.subset_adjoin (Set.mem_singleton (J k)))⟩

def literalNodeOverlapUAlgebra31 : Algebra (chartU k) (Laurent k) :=
  ((chartU k).val : chartU k →ₐ[k] Laurent k).toRingHom.toAlgebra

def literalNodeOverlapWAlgebra31 : Algebra (chartW k) (Laurent k) :=
  ((chartW k).val : chartW k →ₐ[k] Laurent k).toRingHom.toAlgebra

private theorem literalNodeT_isUnit31 : IsUnit (T k) :=
  ⟨⟨T k,J k,TJ k,(mul_comm _ _).trans (TJ k)⟩,rfl⟩

private theorem literalNodeJ_isUnit31 : IsUnit (J k) :=
  ⟨⟨J k,T k,(mul_comm _ _).trans (TJ k),TJ k⟩,rfl⟩

/-- Clear the original U-chart denominator for every Laurent element.
The exponent is finite because this is the literal original overlap. -/
theorem literalNodeOverlap_clearU31 (x : Laurent k) :
    ∃ n : ℕ, T k ^ n * x ∈ chartU k := by
  classical
  let debit : Weight → ℕ := fun q => (-q.2.2).toNat
  let n := x.support.sup debit
  refine ⟨n,?_⟩
  rw [positive_power k n]
  change mul k (mon k (0,0,(n:ℤ))) x ∈ L k
  rw [mul_sum]
  refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
  obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single p (0,0,(n:ℤ)) (1:k)).mp hp
  have hn : (-q.2.2).toNat ≤ n := Finset.le_sup (f := debit) hq
  apply Finsupp.single_mem_supported
  change 0 ≤ (n:ℤ) + q.2.2
  omega

/-- Clear the original W-chart denominator using J, not a substitute
parameter or a map into a new copy of the overlap. -/
theorem literalNodeOverlap_clearW31 (x : Laurent k) :
    ∃ n : ℕ, J k ^ n * x ∈ chartW k := by
  classical
  let debit : Weight → ℕ := fun q => q.2.2.toNat
  let n := x.support.sup debit
  refine ⟨n,?_⟩
  rw [negative_power k n]
  change mul k (mon k (0,0,-(n:ℤ))) x ∈ R k 0
  rw [mul_sum]
  refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
  obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single p (0,0,-(n:ℤ)) (1:k)).mp hp
  have hn : q.2.2.toNat ≤ n := Finset.le_sup (f := debit) hq
  apply Finsupp.single_mem_supported
  change -(n:ℤ) + q.2.2 ≤ 2*((0+q.2.1:ℕ):ℤ)+0
  omega

theorem literalNodeOriginalOverlap_awayU31 :
    letI := literalNodeOverlapUAlgebra31 k
    IsLocalization.Away (literalNodeTInU31 k) (Laurent k) := by
  letI := literalNodeOverlapUAlgebra31 k
  refine literalAway_of_oldDenominators31 (literalNodeTInU31 k)
    (fun x y h => Subtype.ext h) ?_ ?_
  · exact literalNodeT_isUnit31 k
  · intro x
    obtain ⟨n, hn⟩ := literalNodeOverlap_clearU31 k x
    refine ⟨n,⟨T k ^ n * x,hn⟩,?_⟩
    change x * T k ^ n = T k ^ n * x
    exact mul_comm _ _

theorem literalNodeOriginalOverlap_awayW31 :
    letI := literalNodeOverlapWAlgebra31 k
    IsLocalization.Away (literalNodeJInW31 k) (Laurent k) := by
  letI := literalNodeOverlapWAlgebra31 k
  refine literalAway_of_oldDenominators31 (literalNodeJInW31 k)
    (fun x y h => Subtype.ext h) ?_ ?_
  · exact literalNodeJ_isUnit31 k
  · intro x
    obtain ⟨n, hn⟩ := literalNodeOverlap_clearW31 k x
    refine ⟨n,⟨J k ^ n * x,hn⟩,?_⟩
    change x * J k ^ n = J k ^ n * x
    exact mul_comm _ _

theorem literalNodeOriginalOverlap_invU31 :
    letI := literalNodeOverlapUAlgebra31 k
    letI := literalNodeOriginalOverlap_awayU31 k
    IsLocalization.Away.invSelf (S := Laurent k) (literalNodeTInU31 k) = J k := by
  letI := literalNodeOverlapUAlgebra31 k
  letI := literalNodeOriginalOverlap_awayU31 k
  apply regular k (0,0,1)
  exact (IsLocalization.Away.mul_invSelf (S := Laurent k) (literalNodeTInU31 k)).trans (TJ k).symm

theorem literalNodeOriginalOverlap_invW31 :
    letI := literalNodeOverlapWAlgebra31 k
    letI := literalNodeOriginalOverlap_awayW31 k
    IsLocalization.Away.invSelf (S := Laurent k) (literalNodeJInW31 k) = T k := by
  letI := literalNodeOverlapWAlgebra31 k
  letI := literalNodeOriginalOverlap_awayW31 k
  apply regular k (0,0,-1)
  exact (IsLocalization.Away.mul_invSelf (S := Laurent k) (literalNodeJInW31 k)).trans
    ((mul_comm (J k) (T k)).trans (TJ k)).symm

#print axioms literalNodeOverlap_clearU31
#print axioms literalNodeOverlap_clearW31
#print axioms literalNodeOriginalOverlap_awayU31
#print axioms literalNodeOriginalOverlap_awayW31
#print axioms literalNodeOriginalOverlap_invU31
#print axioms literalNodeOriginalOverlap_invW31
end HigherReconstruction.ResidueDual.Node.Cech
end
