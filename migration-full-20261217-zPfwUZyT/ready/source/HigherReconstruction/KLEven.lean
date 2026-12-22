import HigherReconstruction.KIFrame
import HigherReconstruction.D5GeoSuperCoh

/-! An actual degree-zero cocycle in the periodic probe for each even endomorphism, with its matrix and differential. -/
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
open Characteristic.Upper
variable {F : MF S f m n} (y : F.ZE k)

def rawEven : Ar (X F) (X F) 0 :=
  (coord_onto k F (β k y.val) (β_mem k (i:=0) rfl _)).choose

theorem rawEven_read : coord F 0 (rawEven y) = β k y.val :=
  (coord_onto k F (β k y.val) (β_mem k (i:=0) rfl _)).choose_spec

theorem rawEven_closed : (H (X F) (X F)).d 0 (rawEven y) = 0 := by
  apply coord_inj F _
  rw [coord_d k,rawEven_read,map_zero]
  change deriv k (γ k F.block) 0 (β k y.val) = 0
  rw [δβ k F rfl,F.e_z,map_zero]

def onZero (x : (X F).obj.part 0) : (X F).obj.part 0 :=
  ⟨(rawEven y).val x.val,(rawEven y).property 0 x.val x.property⟩

theorem onZero_block (x : (X F).obj.part 0) :
    (finite F).unpackE (basis S n) (basis S m) (onZero y x) =
      y.val.1 ((finite F).unpackE (basis S n) (basis S m) x) := by
  apply (basis S n).equivFun.injective
  erw [(finite F).readE (basis S n) (basis S m) (onZero y x)]
  change (Z2.coord (X F) ((rawEven y).val x.val)) ∘ Sum.inl = _
  rw [Z2.action,← coord_table,rawEven_read,even_table,Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec,add_zero]
  change (LinearMap.toMatrix (basis S n) (basis S n) y.val.1).mulVec
    (Z2.coord (X F) x.val ∘ Sum.inl) = _
  erw [← (finite F).readE (basis S n) (basis S m) x]
  exact LinearMap.toMatrix_mulVec_repr (basis S n) (basis S n) _ _

#print axioms rawEven_read
#print axioms rawEven_closed
#print axioms onZero_block

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
