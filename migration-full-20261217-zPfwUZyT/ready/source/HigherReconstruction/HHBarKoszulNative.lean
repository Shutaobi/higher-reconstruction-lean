import HigherReconstruction.HHBarKoszulDiff
import HigherReconstruction.HHBarKoszulPower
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
/-! Evaluation of each monomial as a true operator times a power of
the square generator q (even branch: a power of u=q²). -/

variable (b : I → P k I)
def flat : ∀ (d : Bool) (n : ℤ), (model b d).c.X n →ₗ[k] Square.Flat k I
  | false,_ => {
      toFun := fun x => (x.val,0)
      map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
      map_smul' := fun a _ => Prod.ext rfl (smul_zero a).symm }
  | true,n => Square.coeff b n

theorem flat_inj (d : Bool) (n : ℤ) : Function.Injective (flat b d n) := by
  cases d
  · exact fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  · exact Square.coeff_injective b n

theorem flat_mul (d : Bool) (e : p+q=n) (x : (model b d).c.X p) (y : (model b d).c.X q) :
    flat b d n ((model b d).m e x y) = Square.product (flat b d p x) (flat b d q y) := by
  cases d
  · change (x.val*y.val,(0 : ordinary k I)) = Square.product (x.val,0) (y.val,0)
    simp [Square.product]
  · rfl

theorem flat_write (d : Bool) (i : ℤ) (hx : wt n x) :
    flat b d (n + Unfold.step d * i)
      (value b d (n + Unfold.step d * i) (write n x hx)) = powQ (Unfold.step d * i) x := by
  cases d
  · change (read k I (n+2*i) (write n x hx),0) = powQ (2*i) x
    rw [powQ,if_pos (by omega),read_same (q:=n+2*i) hx (by omega),show n+2*i-n=2*i by omega]
  · change (read k I (n+1*i) (write n x hx),read k I (n+1*i-1) (write n x hx)) = powQ (1*i) x
    rw [one_mul,powQ]
    split
    · rw [read_same (q:=n+i) hx (by omega),read_zero (q:=n+i-1) hx (by omega),
        show n+i-n=i by omega]
    · rw [read_zero (q:=n+i) hx (by omega),read_same (q:=n+i-1) hx (by omega),
        show (n+i-1-n)/2=i/2 by omega]

def native (d : Bool) (n : ℤ) :
    Letters k (Label k I × ℤ) →ₗ[k] Square.Flat k I :=
  (flat b d n).comp ((value b d n).comp Unfold.forget)

theorem native_label (d : Bool) (a : Label k I × ℤ) (e : Unfold.wt d g a = n-1) :
    native b d n (Finsupp.single a 1) = powQ (Unfold.step d * a.2) (rep a.1) := by
  have eq : n = g a.1+1 + Unfold.step d * a.2 := by unfold Unfold.wt at e; omega
  rw [native,LinearMap.comp_apply,LinearMap.comp_apply,Unfold.forget_single,← write_rep a.1,eq,
    flat_write]

#print axioms flat_write
#print axioms native_label
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
