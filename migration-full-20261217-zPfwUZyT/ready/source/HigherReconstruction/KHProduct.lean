import HigherReconstruction.KHCoord

/-! Composition, identity and Koszul differential agree strictly, not just on cohomology. -/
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
open Characteristic.Upper DiagonalWeights BarCoderivation
variable (F : MF S f m n)

theorem table_mul (a b : Ambient S m n) :
    table S m n (a*b) = table S m n a * table S m n b :=
  LinearMap.toMatrix_comp _ _ _ _ _

theorem coord_product (e : i+j=l) (a : Ar (X F) (X F) i) (b : Ar (X F) (X F) j) :
    coord F l (op e a b) = coord F i a * coord F j b := by
  apply (table S m n).injective
  rw [table_mul,coord_table,coord_table,coord_table,Z2.mul]

theorem coord_one : coord F 0 (idP (X F)) = 1 := by
  apply (table S m n).injective
  rw [coord_table]
  letI : DecidableEq (X F).frame.idx := inferInstanceAs (DecidableEq (Fin n ⊕ Fin m))
  exact (Z2.identity (X F)).trans (LinearMap.toMatrix_id _).symm

variable (k)
theorem coord_odd : coord F 1 (Z2.odd (X F)) = γ k F.block := by
  apply (table S m n).injective
  rw [coord_table,odd_table]
  refine (((finite F).framed (basis S n) (basis S m)).read_odd).trans ?_
  apply Matrix.ext
  rintro (a|a) (b|b) <;>
    simp only [FiniteMF.framed,FiniteMF.blocks,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      LinearMap.toMatrix_apply] <;> rfl

theorem coord_d (a : Ar (X F) (X F) i) :
    coord F (i+1) ((H (X F) (X F)).d i a) = (data k F).D i (coord F i a) := by
  change _ = deriv k (γ k F.block) i (coord F i a)
  rw [Z2.formula,map_sub,coord_product,coord_odd k F,deriv_eq]
  unfold twist koszulSign
  split
  · rw [one_smul,coord_product,coord_odd k F]
  · rw [map_neg,neg_one_smul,coord_product,coord_odd k F]

#print axioms coord_product
#print axioms coord_one
#print axioms coord_odd
#print axioms coord_d

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
