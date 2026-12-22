import HigherReconstruction.CorrectedLiftProduct
import HigherReconstruction.KoszulHessianProduct

/-!
# Hessian boundary for two degree-one corrected-only cycle lifts

The literal projected End product is the wedge product up to the
actual Hessian boundary. This theorem is for two degree-one cycles;
it makes no claim of global multiplicativity of the projection.
-/

namespace HigherReconstruction.CorrectedDegreeOneBoundary

open CompletedDiagonalOperators CompletedDiagonalFormal CompletedDiagonalCliffordMap
open CompletedDiagonalSpecialization CompletedMixedCoordinates CorrectedCycleLifts
open CorrectedLiftProduct FormalDiagonalHessian FormalSeriesPartial
open KoszulHessian KoszulHessianProduct

noncomputable section

section Generic

variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]

def semilinearBilin (f : R →+* T) (s : T →+* R) (hs : ∀ r, f (s r) = r)
    (g : W →ₛₗ[s] V) (B : LinearMap.BilinForm R V) : LinearMap.BilinForm T W :=
  LinearMap.mk₂ T (fun x y ↦ f (B (g x) (g y)))
    (fun x y z ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r x y ↦ by
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, hs])
    (fun x y z ↦ by
      change f (B (g x) (g (y + z))) = f (B (g x) (g y)) + f (B (g x) (g z))
      rw [map_add, map_add, map_add])
    (fun r x y ↦ by
      simp only [map_smulₛₗ, smul_eq_mul, map_mul, RingHom.id_apply, hs])

theorem semilinearBilin_apply (f : R →+* T) (s : T →+* R) (hs : ∀ r, f (s r) = r)
    (g : W →ₛₗ[s] V) (B : LinearMap.BilinForm R V) (x y : W) :
    semilinearBilin f s hs g B x y = f (B (g x) (g y)) := rfl

end Generic

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def hessScale (k I : Type*) [Field k] : Target k I :=
  AddMonoidAlgebra.single 0 (MvPowerSeries.C (-((2 : k)⁻¹)))

def quadraticHessian (F : P k I) : LinearMap.BilinForm (Target k I) (TargetVectors k I) :=
  hessBilin (deriv (k := k)) (diagonalWeight F) (hessScale k I)

def specializedCorrectionForm (F : P k I) :
    LinearMap.BilinForm (Target k I) (TargetVectors k I) :=
  semilinearBilin specialize sectionMap specialize_section cVectorLift
    (mixedBilin period (corr (embedPotential F)))

omit [CharZero k] in
theorem specializedCorrectionForm_apply (F : P k I) (x y : TargetVectors k I) :
    specializedCorrectionForm F x y = correctionScalar F x y := rfl

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem hessScale_coefficient (G : P k I) :
    MvPowerSeries.C (-((2 : k)⁻¹)) * G = -(((2 : k)⁻¹) • G) := by
  rw [MvPowerSeries.c_eq_algebraMap, ← Algebra.smul_def, neg_smul]

theorem specializedCorrectionForm_basis (F : P k I) (i j : Option I) :
    specializedCorrectionForm F (Pi.single i 1) (Pi.single j 1) =
      quadraticHessian F (Pi.single i 1) (Pi.single j 1) := by
  rw [specializedCorrectionForm_apply, quadraticHessian, hessBilin_basis]
  cases i with
  | none => cases j <;> simp [basis_correction, hEntry]
  | some i =>
    cases j with
    | none => simp [basis_correction, hEntry]
    | some j =>
      rw [basis_correction_hessian]
      simp only [hessScale, deriv, diagonalWeight, periodicDeriv_single,
        AddMonoidAlgebra.single_mul_single, zero_add, hessScale_coefficient]

theorem specializedCorrectionForm_eq (F : P k I) :
    specializedCorrectionForm F = quadraticHessian F := by
  apply (Pi.basisFun (Target k I) (Option I)).ext
  intro i
  apply (Pi.basisFun (Target k I) (Option I)).ext
  intro j
  simpa only [Pi.basisFun_apply] using specializedCorrectionForm_basis F i j

/-- Under the literal projection, the product of two actual c-only
degree-one cycle lifts differs from their wedge product by a boundary. -/
theorem degreeOne_product_boundary (F : P k I) (x y : TargetVectors k I)
    (hx : row (diagonalWeight F) x = 0) (hy : row (diagonalWeight F) y = 0) :
    ∃ b : Ext (Target k I) (TargetVectors k I),
      contract (row (diagonalWeight F)) b =
        projectEnd F (liftEnd F (ExteriorAlgebra.ι (Target k I) x) *
          liftEnd F (ExteriorAlgebra.ι (Target k I) y)) -
        ExteriorAlgebra.ι (Target k I) x * ExteriorAlgebra.ι (Target k I) y := by
  let B := quadraticHessian F
  let X := CliffordAlgebra.ι B.toQuadraticMap x
  let Y := CliffordAlgebra.ι B.toQuadraticMap y
  have hx' : CliffordAlgebra.contractLeft (row (diagonalWeight F)) X = 0 := by
    change CliffordAlgebra.contractLeft _ (CliffordAlgebra.ι B.toQuadraticMap x) = 0
    rw [CliffordAlgebra.contractLeft_ι, hx, map_zero]
  have hy' : CliffordAlgebra.contractLeft (row (diagonalWeight F)) Y = 0 := by
    change CliffordAlgebra.contractLeft _ (CliffordAlgebra.ι B.toQuadraticMap y) = 0
    rw [CliffordAlgebra.contractLeft_ι, hy, map_zero]
  have hs (v : TargetVectors k I) :
      KoszulWick.symbol B (CliffordAlgebra.ι B.toQuadraticMap v) =
        ExteriorAlgebra.ι (Target k I) v :=
    CliffordAlgebra.changeForm_ι (KoszulWick.form_change B) v
  obtain ⟨b, hb⟩ := formal_product_boundary F (hessScale k I) X Y hx' hy'
  change contract (row (diagonalWeight F)) b =
    KoszulWick.symbol B (X * Y) - KoszulWick.symbol B X * KoszulWick.symbol B Y at hb
  refine ⟨b, ?_⟩
  rw [projectEnd_two_lifts, ← specializedCorrectionForm_apply, specializedCorrectionForm_eq]
  dsimp only [X, Y] at hb
  simp only [KoszulWick.symbol_wedge, hs, KoszulWick.c, CliffordAlgebra.contractLeft_ι] at hb
  simpa only [B] using hb

#print axioms specializedCorrectionForm_eq
#print axioms degreeOne_product_boundary

end

end HigherReconstruction.CorrectedDegreeOneBoundary

