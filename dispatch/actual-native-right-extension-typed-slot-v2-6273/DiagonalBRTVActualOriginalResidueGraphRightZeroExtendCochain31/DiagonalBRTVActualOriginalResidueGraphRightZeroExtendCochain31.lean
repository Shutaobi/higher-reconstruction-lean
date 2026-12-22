import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightZeroExtendMultilinear31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! An actual native Hochschild cochain in the same degree. This
is an extension by zero on words, not an assertion that this
extension commutes with the Hochschild differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

def originalResidueGraphRightZeroExtend31 (r : ℤ) (f : multilinearTerms31 (D) r) :
    multilinearTerms31 (G) r :=
  actualWalkTerm31 (originalResidueGraphRightZeroExtendTerms31 S (rawCoeff31 f.val))
    (originalResidueGraphRightZeroExtendTerms_multilinear31 S (rawCoeff31 f.val) f.property)

theorem originalResidueGraphRightZeroExtend31_map {r n : ℤ} {X Y : S.supported.Obj}
    (f : multilinearTerms31 (D) r) (U : Table.Walk (D) X Y) (h : U.deg+r=n) :
    rawCoeff31 (originalResidueGraphRightZeroExtend31 S r f).val (U.map (J))
      (by rw [deg_map,h]) = (show ((G).hom (.inr X) (.inr Y)).X n from rawCoeff31 f.val U h) := by
  exact (actualWalkTerm31_eval (originalResidueGraphRightZeroExtendTerms31 S (rawCoeff31 f.val))
    (originalResidueGraphRightZeroExtendTerms_multilinear31 S (rawCoeff31 f.val) f.property)
    (U.map (J)) (by rw [deg_map,h])).trans
      (originalResidueGraphRightZeroExtendTerms_map31 S (rawCoeff31 f.val) U h)

#print axioms originalResidueGraphRightZeroExtend31
#print axioms originalResidueGraphRightZeroExtend31_map
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
