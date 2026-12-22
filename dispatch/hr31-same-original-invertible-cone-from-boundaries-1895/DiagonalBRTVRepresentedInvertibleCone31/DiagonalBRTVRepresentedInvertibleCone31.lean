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
open DiagonalTriangle (mappingCone mappingCone_boundary_of_quasi31)
open DiagonalEnriched (boundaries boundary_at boundary_lift boundary_map)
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
  have hB (n : ℤ) (x : (mappingCone (post Z c.f)).X n)
      (hx : (mappingCone (post Z c.f)).d n x = 0) :
      x ∈ boundaries (mappingCone (post Z c.f)) n := by
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, n=j+1 := ⟨n-1,by omega⟩
    exact (boundary_at x).mpr (mappingCone_boundary_of_quasi31 (post Z c.f) hq j x hx)
  obtain ⟨x,hx,hb⟩ := boundary_lift (c.check Z) (hc Z) (L.id Z) (L.closed Z)
  have hy := boundary_map (c.check Z) x (hB 0 x hx)
  have hId : L.id Z ∈ boundaries (L.hom Z Z) 0 := by
    have ht := Submodule.add_mem _ hb hy
    rwa [sub_add_cancel] at ht
  let z : (L.hom Z Z).X ((-1:ℤ)+1) := L.id Z
  have hz : z ∈ boundaries (L.hom Z Z) ((-1:ℤ)+1) := hId
  exact (boundary_at (D:=L.hom Z Z) (n:=(-1:ℤ)) z).mp hz

#print axioms coneEpsilonOfInvertible31
end HigherReconstruction.PointRecovery.Morita.Table.Test
end
