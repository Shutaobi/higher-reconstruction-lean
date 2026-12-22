import HigherReconstruction.LHWalk
import HigherReconstruction.LGRoute

/-! No pathwise choice occurs. Reindex the existing local inclusion
at the vertex, not its cohomology classes or the marked corner arrow. -/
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


variable (h : LHInput k) {Y : Live k} {Q : Frame Y}
   (p : COS.Zigzag (Assemble.dg (HExt.model b false)) Y.val)
   {R : Coordinates Y} (v : PlusDown R Q)

def obtained : Cross (b:=b) live Q p :=
  ⟨panel h,present (X:=V) (Y:=Y) h p,chosenBasis V,R,
   (placed h V).down,(placed h Y).up.reindex R,v⟩

theorem entered :
    (obtained (b:=b) live h p v).enter.f = (placed h V).down.f := rfl

theorem exited :
    R.take.comp (expand (obtained (b:=b) live h p v).leave.f) =
      (chosenBasis Y).take.comp (expand (placed h Y).up.f) :=
  (placed h Y).up.reindex_all R

theorem reverse_corner :
    (A.crossed live (obtained (b:=b) live h p v)).stop.f =
      through R.phaseArrow v.f := rfl

#print axioms obtained
#print axioms entered
#print axioms exited
#print axioms reverse_corner
end HigherReconstruction.ContactDescent.Small.SplitRecord
end
