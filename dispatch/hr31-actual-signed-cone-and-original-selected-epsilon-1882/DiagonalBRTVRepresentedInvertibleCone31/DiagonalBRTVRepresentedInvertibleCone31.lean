import HigherReconstruction.DiagonalBRTVMappingConeQuasiBoundary31
import HigherReconstruction.DiagonalBRTVIdentity
import HigherReconstruction.DiagonalBRTVAdmit

/-!
The object representing the actual Yoneda cone of a specified closed
arrow has a degree -1 contraction if the arrow's class is invertible.
The result contracts this exact represented object, not a different
zero object. The closed arrow used in the Match is the original one.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Test
open DiagonalClasses (pick cls_pick)
open DiagonalTower (Quasi)
open DiagonalTriangle (mappingCone_boundary_of_quasi31)
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O} {X Y Z : O}
variable (c : L.Test X Y Z)

theorem coneEpsilonOfInvertible31 (hc : c.represents) (hf : L.Invertible (degreeZero c.f)) :
    ∃ ε : (L.hom Z Z).X (-1), (L.hom Z Z).d (-1) ε = L.id Z := by
  obtain ⟨g,hgf,hfg⟩ := hf
  let m : L.Match X Y :=
    ⟨c.f, pick _ _ g,
      by simpa only [degreeZero,cls_pick] using hgf,
      by simpa only [degreeZero,cls_pick] using hfg⟩
  have hq : Quasi (post Z c.f) := m.post_quasi Z
  obtain ⟨x,hx,w,hw⟩ := (hc Z).lift (-1) (L.id Z) (L.closed Z)
  obtain ⟨y,hy⟩ := mappingCone_boundary_of_quasi31 (post Z c.f) hq (-1) x hx
  refine ⟨(c.check Z).app (-1) y + w,?_⟩
  rw [map_add, (c.check Z).comm, hy]
  exact hw

#print axioms coneEpsilonOfInvertible31
end HigherReconstruction.PointRecovery.Morita.Table.Test
end
