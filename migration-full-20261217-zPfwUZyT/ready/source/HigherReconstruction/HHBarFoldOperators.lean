import HigherReconstruction.HHBarFoldSmithD
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! The literal correspondence of all matrices with the parity
representatives. No unit or cohomology test is used as a proxy. -/
open HigherReconstruction.BarDesuspension (sign_smul_involutive)
open HigherReconstruction.Characteristic.Unfold.Smith

def matrices (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Letters k (Label k I) ≃ₗ[k] Plain k I where
  toFun x := swap k I (readAt k I x)
  invFun z := (readAt k I).symm ((swap k I).symm z)
  map_add' x y := by rw [map_add,map_add]
  map_smul' a x := by rw [map_smul,swap_scale,RingHom.id_apply]
  left_inv x := by simp only [AlgEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  right_inv z := by simp only [LinearEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

theorem matrices_write (hx : wt n x) : matrices k I (write n x hx) = specialize k I x := by
  change swap k I (readAt k I (write n x hx)) = _
  rw [readAt_write]; rfl

def atom (a : Label k I) : Plain k I := matrices k I (Finsupp.single a 1)

theorem atom_eq (a : Label k I) : atom a = specialize k I (rep a) := by
  rw [← matrices_write (rep_wt a),write_rep]; rfl

theorem twist_sign {M : Type*} [AddCommGroup M] [Module k M] (n : ℤ) (x : M) :
    twist n x = koszulSign k n • x := by
  unfold twist koszulSign
  split
  · rw [one_smul]
  · rw [neg_one_smul]

theorem atom_parity (a : Label k I) :
    parity (atom a) = koszulSign k (g a+1) • atom a := by
  rw [atom_eq,specialize_apply,← swap_parity,lower_parity (rep_wt a),twist_map,twist_sign (k:=k)]

theorem matrices_d (b : I → P k I) (a : Label k I) :
    matrices k I (raw b [a]) = delta (smithD b) (atom a) := by
  rw [raw,b₁,matrices_write,specialize_delta,atom_eq]

theorem matrices_mul (a c : Label k I) :
    matrices k I (times a c) = atom a * atom c := by
  rw [times,matrices_write,map_mul,atom_eq,atom_eq]

theorem matrices_left (b : I → P k I) (a c : Label k I) :
    matrices k I (raw b [a,c]) = koszulSign k (g a) • (atom a * atom c) := by
  rw [raw,map_smul,matrices_mul]

theorem matrices_right_d (b : I → P k I) (a : Label k I) :
    matrices k I (adjust g (raw b) [a]) = delta (smithD b) (parity (atom a)) := by
  have h : adjust g (raw b) [a] = koszulSign k (g a+1) • raw b [a] :=
    by rw [← unary_adjust g (raw b) a,sign_smul_involutive]
  rw [h,map_smul,matrices_d,atom_parity,plain_smul,plain_smul,map_smul]

theorem matrices_right_mul (b : I → P k I) (a c : Label k I) :
    matrices k I (adjust g (raw b) [a,c]) = atom a * parity (atom c) := by
  have h := binary_adjust g (raw b) a c
  rw [raw,sign_smul_involutive] at h
  have h' : adjust g (raw b) [a,c] = koszulSign k (g c+1) • times a c :=
    by rw [← h,sign_smul_involutive]
  rw [h',map_smul,matrices_mul,atom_parity,plain_smul,plain_smul,mul_smul_comm]

#print axioms matrices_write
#print axioms atom_parity
#print axioms matrices_d
#print axioms matrices_left
#print axioms matrices_right_d
#print axioms matrices_right_mul
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
