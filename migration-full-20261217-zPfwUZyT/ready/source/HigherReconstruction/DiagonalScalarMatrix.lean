import HigherReconstruction.DiagonalScalarTarget
import HigherReconstruction.DiagonalPairFrame

/-!
# Change both factors of Y to the same diagonal coefficient ring

The reduction is multiplicative on actual endomorphism matrices; no
completion or cohomological flatness hypothesis is required here.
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

section
variable {R T : Type*} [CommRing R] [CommRing T]
abbrev E (R I : Type*) [CommRing R] := Ops R (I → R)
abbrev coeffs (f : E R I) (i j : Leg I) :=
  (exteriorPiBasis R I).repr (f (exteriorPiBasis R I j)) i

def changeRing (I : Type*) [Fintype I] (φ : R →+* T) : E R I →+* E T I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis T I)).symm.toRingHom.comp
    (φ.mapMatrix.comp (LinearMap.toMatrixAlgEquiv (exteriorPiBasis R I)).toRingHom)

theorem coeffs_ext {f g : E R I} (h : ∀ i j, coeffs f i j = coeffs g i j) : f = g := by
  apply (exteriorPiBasis R I).ext
  intro j
  apply (exteriorPiBasis R I).repr.injective
  exact Finsupp.ext fun i => h i j

theorem change_coeffs (φ : R →+* T) (f : E R I) (i j : Leg I) :
    coeffs (changeRing I φ f) i j = φ (coeffs f i j) := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply]
  change (LinearMap.toMatrixAlgEquiv (exteriorPiBasis T I))
    ((LinearMap.toMatrixAlgEquiv (exteriorPiBasis T I)).symm _) i j = _
  rw [AlgEquiv.apply_symm_apply,RingHom.comp_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
  change φ ((LinearMap.toMatrixAlgEquiv (exteriorPiBasis R I)) f i j) = _
  rw [LinearMap.toMatrixAlgEquiv_apply]

theorem coeffs_smul (c : R) (g : E R I) (i j : Leg I) :
    coeffs (c • g) i j = c * coeffs g i j := by
  rw [coeffs,LinearMap.smul_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem change_smul (φ : R →+* T) (a : R) (f : E R I) :
    changeRing I φ (a • f) = φ a • changeRing I φ f := by
  apply coeffs_ext
  intro i j
  rw [change_coeffs,coeffs_smul,coeffs_smul,change_coeffs,map_mul]

theorem change_scalar (φ : R →+* T) (a : R) :
    changeRing I φ (scalar a) = scalar (φ a) := by
  change changeRing I φ (a • (1 : E R I)) = φ a • (1 : E T I)
  rw [change_smul,map_one]
end

abbrev ordinary (k I : Type*) [Field k] := End (P k I) I
abbrev red (k I : Type*) [Field k] [Fintype I] :
    End (Coeff k I) I →+* ordinary k I := changeRing I specialize
abbrev up (k I : Type*) [Field k] [Fintype I] :
    ordinary k I →+* End (Coeff k I) I := changeRing I sectionMap

theorem red_up (f : ordinary k I) : red k I (up k I f) = f := by
  apply coeffs_ext
  intro i j
  rw [red,up,change_coeffs,change_coeffs,specialize_section]

theorem red_wt {n : ℤ} {f : End (Coeff k I) I} (hf : wt n f) : wt n (red k I f) := by
  intro i j
  change Mono _ (coeffs (changeRing I specialize f) i j)
  rw [change_coeffs]
  exact spec_degree _ _ (hf i j)

theorem up_wt {n : ℤ} {f : ordinary k I} (hf : wt n f) : wt n (up k I f) := by
  intro i j
  change Mono _ (coeffs (changeRing I sectionMap f) i j)
  rw [change_coeffs]
  exact lift_degree _ _ (hf i j)

#print axioms change_coeffs
#print axioms change_smul
#print axioms red_up
#print axioms red_wt
end
end HigherReconstruction.DiagonalOrdinary
