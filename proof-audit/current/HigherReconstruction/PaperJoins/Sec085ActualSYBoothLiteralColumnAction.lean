import HigherReconstruction.PaperJoins.Sec085ActualSYBoothLiteralColumnBoundary
import HigherReconstruction.PaperJoins.Sec085StrictDerivedQuotientEvalFromIdempotentBoundary

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory HigherReconstruction.Periodic
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded BRTV.BoundedCoh BRTV.BoundedQuotient
open BRTV.SYStalk.CWArityRows31
open HHPrimitive.COS HHBarMap.DGSide DiagonalWeights
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Λ" => Module.End R (R × M)
local notation "SrcQ" => (actualSYBoothSourceData85 k R M)
local notation "ecol" => (actualSYBoothColumnEval85 R M)
local notation "SYtbl" => actualSYTable31 k (R:=R)
local notation "ColObj" => object (actualSYBoothColumnCoh85 R M)
local notation "Y" => (actualSYBoothColumnEnd85 k R M)

def actualSYCanonicalBoothPsi85 :
    StrictDG (full (SrcQ)).W (full (SrcQ)).d (Y).W (Y).d := by
  let h := nativeBoothActualRegularBoundary85 k R M
  let s := Classical.choose h
  have hs := (Classical.choose_spec h).1
  have hd := (Classical.choose_spec h).2
  exact nativeBoothStrictEval85 (SrcQ) (Y) (nativeBoothActualRegularCoeff85 k R M)
    (nativeBoothActualRegularGrade85 k R M) (nativeBoothActualRegularClosed85 k R M) s hs hd

theorem actualSYCanonicalBoothPsi_onCoeff85 (a : Λ) :
    (actualSYCanonicalBoothPsi85 k R M).alg ((SrcQ).i a) =
      nativeBoothActualRegularCoeff85 k R M a :=
  nativeBoothStrictEval_onCoeff85 (SrcQ) (Y)
    (nativeBoothActualRegularCoeff85 k R M)
    (nativeBoothActualRegularGrade85 k R M) (nativeBoothActualRegularClosed85 k R M)
    (Classical.choose (nativeBoothActualRegularBoundary85 k R M))
    (Classical.choose_spec (nativeBoothActualRegularBoundary85 k R M)).1
    (Classical.choose_spec (nativeBoothActualRegularBoundary85 k R M)).2 a

#print axioms actualSYCanonicalBoothPsi85
#print axioms actualSYCanonicalBoothPsi_onCoeff85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
