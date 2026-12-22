import HigherReconstruction.KLClass
import HigherReconstruction.KLEven

/-! The same literal cocycle passes to the Roll class under the chosen strict projection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ} {f : S}
  {i j l : ℤ}
open Characteristic.Upper Assemble
variable {F : MF S f m n} (y : F.ZE k)

def mLabel : (world k f).dg.Hom (X F) (X F) 0 :=
  DiagonalClasses.cls (index k F).c 0 ⟨rawEven y,rawEven_closed y⟩

theorem mLabel_read :
    (dgEdge k F).equiv 0 (toClass ((world k f).dg.atLabel (X F)) 0 (mLabel y)) =
      (Roll.classesE k F (i:=0) rfl).q y := by
  refine sheet_class (projection k F) (verified k F) ⟨rawEven y,rawEven_closed y⟩
    (Roll.cycleE k F (i:=0) rfl y) ?_
  exact congrArg ((data k F).atom 0) (Subtype.ext (rawEven_read y))

#print axioms mLabel
#print axioms mLabel_read

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
