import HigherReconstruction.DiagonalBRTVCompare
import HigherReconstruction.DiagonalBRTVConvention
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
open HigherReconstruction.Periodic (Cat)
variable {A : Type u} [CommRing A] {p : Periodic A} {φ : k →+* A}
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {B : Cat.DG k L}

/-- Triangles for a fixed zigzag now follow from its dg arrows:
there is no extra triangulated-compatibility supposition on that
zigzag. The sole convention compares the target's independent Dist
field with the pretriangulated structure of its own dg presentation. -/
theorem exact_of_cones (r : Route (factors p φ) B.world.enhancement)
    (h : B.ConeConvention) : ExactTriangles r := by
  constructor
  · intro U V X Y Z e hx hy hz
    exact (h.triples X Y Z).mpr ((r.cone hx hy hz).mp ((Regrade.down U).cone φ e))
  · intro U V X Y Z a b c t hx hy
    obtain ⟨W,hw⟩ := r.total.2 Z
    obtain ⟨d,hd⟩ := (r.cone hx hy hw).mpr ((h.triples X Y Z).mp ⟨a,b,c,t⟩)
    obtain ⟨m⟩ := FromTest.comparison_match d hd
    exact ⟨FromTest.ext d,r.replete m.rev (Table.Match.refl _ _) hw⟩

#print axioms exact_of_cones
end Slice

end HigherReconstruction.PointRecovery.Morita
end
