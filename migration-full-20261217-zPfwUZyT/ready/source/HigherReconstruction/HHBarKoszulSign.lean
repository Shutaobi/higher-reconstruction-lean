import HigherReconstruction.HHBarKoszulNative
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
/-! The suspension sign is in the first *shifted* degree p−1;
the Clifford crossing sign is in the second *unshifted* degree.
The crossing sign is absorbed by native multiplication. -/



variable (b : I → P k I)
theorem strip_shift {A : Type*} (i : ℤ) (x : Letters k (A × ℤ)) :
    Unfold.forget (Unfold.shift i x) = Unfold.forget x := by
  have eq : Unfold.forget.comp (Unfold.shift (k:=k) (B:=A) i) = Unfold.forget := by
    apply Finsupp.lhom_ext
    intro a r
    rw [LinearMap.comp_apply,Unfold.shift_single,Unfold.forget_single,Unfold.forget_single]
  exact LinearMap.congr_fun eq x

theorem strip_binary (d : Bool) (a c : Label k I) (i j : ℤ) :
    Unfold.forget (operations b d [(a,i),(c,j)]) =
      koszulSign k (Unfold.wt d g (a,i)) •
      koszulSign k (Unfold.step d*i*(g c+1)) • times a c := by
  rw [operations,Unfold.binary d g a c i j (times a c)
    (show raw b [a,c] = koszulSign k (g a) • times a c by rfl),
    map_smul,map_smul,strip_shift,Unfold.forget_move]

theorem label_product (d : Bool) (e : p+q=n) (a c : Label k I × ℤ)
    (ha : Unfold.wt d g a = p-1) (hc : Unfold.wt d g c = q-1) :
    native b d n (operations b d [a,c]) =
      koszulSign k (p-1) • Square.product
        (native b d p (Finsupp.single a 1)) (native b d q (Finsupp.single c 1)) := by
  rw [native_label b d a ha,native_label b d c hc,
    powQ_mul _ _ _ (rep_wt c.1)]
  obtain ⟨a,i⟩ := a
  obtain ⟨c,j⟩ := c
  have he : n = g a+1+(g c+1)+Unfold.step d*(i+j) := by
    simp only [Unfold.wt] at ha hc
    rw [mul_add]
    omega
  rw [native,LinearMap.comp_apply,LinearMap.comp_apply,strip_binary,ha,
    map_smul,map_smul,map_smul,map_smul,times,he,flat_write,mul_add (Unfold.step d) i j]

#print axioms strip_binary
#print axioms label_product
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
