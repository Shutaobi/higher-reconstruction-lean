import HigherReconstruction.DiagonalOrdinaryCAR
import HigherReconstruction.DiagonalExteriorOperators

/-!
# Restriction of B to the closed point and its true degreewise kernel
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalPoint DiagonalPowerBoxes
open DiagonalResidue
variable {b : I → P k I}

def origin (k I : Type*) [Field k] : Target k I →+* Periodic k :=
  AddMonoidAlgebra.mapRangeRingHom ℤ MvPowerSeries.constantCoeff

def small (k I : Type*) [Field k] [Fintype I] : ordinary k I →+* End k I :=
  changeRing I (origin k I)

omit [Fintype I] in
theorem origin_single (q : ℤ) (x : P k I) :
    origin k I (AddMonoidAlgebra.single q x) = AddMonoidAlgebra.single q (constantCoeff x) :=
  AddMonoidAlgebra.mapRangeRingHom_single _ _ _

omit [Fintype I] in
theorem origin_coeff (x : Target k I) (q : ℤ) :
    origin k I x q = constantCoeff (x q) := by
  rw [origin,AddMonoidAlgebra.mapRangeRingHom_apply]

theorem small_entry (f : ordinary k I) (i j : Leg I) :
    coeffs (small k I f) i j = origin k I (coeffs f i j) := change_coeffs _ _ _ _

theorem small_wt {n : ℤ} {f : ordinary k I} (h : wt n f) : wt n (small k I f) := by
  intro i j q hq
  change coeffs (small k I f) i j q = 0
  rw [small_entry,origin_coeff]
  exact (congrArg constantCoeff (h i j q hq)).trans (map_zero _)

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 470000 in
theorem small_zero (b : I → P k I) (n : ℤ) (x : (unrestrict b).X n) :
    small k I x.val = 0 ↔ x ∈ cut k ((unrestrict b).X n) (Finset.univ : Finset I) 0 := by
  constructor
  · intro h
    apply (mem_cut ((ordered b).basis n) _ _ x).mpr
    intro ij
    change ((ordered b).basis n).repr x ij ∈ _
    have hrepr : ((ordered b).basis n).repr x ij =
        coeffs x.val ij.val.1 ij.val.2 (numerator (len I) n ij.val / 2) :=
      Module.Basis.ofEquivFun_repr_apply
        (LinearEquiv.ofBijective (extract (exteriorPiBasis (Target k I) I) (len I) n)
          ⟨extract_injective _ _ _, extract_surjective _ _ _⟩) x ij
    rw [hrepr,zero_box,← origin_coeff,← small_entry,h]
    simp [coeffs]
  · intro h
    refine Submodule.smul_induction_on (p := fun f : (unrestrict b).X n => small k I f.val = 0)
      h ?_ ?_
    · intro a ha y _
      change changeRing I (origin k I) (a • y.val) = 0
      rw [← IsScalarTower.algebraMap_smul (Target k I) a,change_smul]
      have hz : origin k I (algebraMap (P k I) (Target k I) a) = 0 := by
        change origin k I (AddMonoidAlgebra.single 0 a) = 0
        rw [origin_single,(zero_box _).mp ha,AddMonoidAlgebra.single_zero]
      rw [hz,zero_smul]
    · intro a c ha hc
      rw [Submodule.coe_add,(small k I).map_add,ha,hc,zero_add]

theorem small_D (h : ∀ i, constantCoeff (b i) = 0) : small k I (D b) = 0 := by
  rw [small,D,change_factorization]
  simp only [origin_single,constantCoeff_X,h,AddMonoidAlgebra.single_zero]
  rw [factorization,rowAll]
  simp only [zero_smul,Finset.sum_const_zero,map_zero,zero_add]
  exact map_zero (wedge (R := Periodic k) (V := I → Periodic k))

theorem small_boundary (h : ∀ i, constantCoeff (b i) = 0) (x : ordinary k I) :
    small k I (delta (D b) x) = 0 := by
  rw [delta_apply,(small k I).map_sub,(small k I).map_mul,(small k I).map_mul,small_D h,
    zero_mul,mul_zero,sub_zero]

#print axioms small_zero
#print axioms small_D
#print axioms small_boundary
end
end HigherReconstruction.DiagonalOrdinary
