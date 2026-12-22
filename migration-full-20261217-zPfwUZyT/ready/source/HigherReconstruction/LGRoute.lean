import HigherReconstruction.LFSource
import HigherReconstruction.LFCancel
import HigherReconstruction.HHBCNativeDown

/-! The original full split fixes all source rows. At the other end
the marked target transfer is read in the matching signed frame.
Neither middle traversal nor native strict dg edge is relabeled. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SplitRecord
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide Native
open scoped Classical
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 32000
set_option maxRecDepth 2300
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} (A : SplitRecord b J)
local notation "Kdg" => (Assemble.dg (HExt.model b false))
local notation "Z" => (HExt.model b false)
variable (live : Nontrivial (COS.H (Assemble.dg (HExt.model b false)) 0))
local notation "V" => (SplitRecord.origin (b:=b) live)

structure Cross {Y : Live k} (Q : Frame Y) (p : COS.Zigzag Kdg Y.val) where
  family : ∀ L : Live k, Frame L
  steps : Walk family (X:=V) (Y:=Y) p
  domain : Coordinates V
  codomain : Coordinates Y
  enter : Down domain (family V)
  leave : Up codomain (family Y)
  stop : PlusDown codomain Q

variable {Y : Live k} {Q : Frame Y} {p : COS.Zigzag (Assemble.dg (HExt.model b false)) Y.val}
  (T : Cross (b:=b) live Q p)

def crossed : Ends (A.frame live).conjugate Q.conjugate p :=
  ⟨T.family,T.steps,T.domain,T.codomain,A.actualUp live T.domain,T.enter,T.leave,T.stop.asDown⟩

def comparison : Typed (A.frame live) Q p := (A.crossed live T).result.clean

theorem on_rows : (A.comparison live T).f = (A.crossed live T).result.f := rfl

theorem on_classes (j : Sigma J) (n : ℤ) :
    Q.mark ((A.comparison live T).f [j]) n =
      p.equiv n ((A.frame live).mark (Finsupp.single j 1) n) := by
  rw [← unary_single (A.comparison live T).f j,(A.comparison live T).first]
  change Q.mark (Q.mark.symm ((DFinsupp.mapRange.linearEquiv p.equiv)
    ((A.frame live).mark (Finsupp.single j 1)))) n = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

#print axioms Cross
#print axioms crossed
#print axioms comparison
#print axioms on_rows
#print axioms on_classes
end HigherReconstruction.ContactDescent.Small.SplitRecord
end
