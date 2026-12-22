import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSubword31

/-! The classifier recovers the very same native right input under
the original embedding. Its output is never merely a word
with the same class or the same sequence of degrees. -/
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

theorem originalResidueGraphRightSubword_map31 {X Y : S.supported.Obj}
    (U : Table.Walk (D) X Y) :
    originalResidueGraphFindRightSubword31 S (U.map (J)) = some ⟨U,rfl⟩ := by
  induction U with
  | nil => rfl
  | @cons Y Z p a U ih =>
    change originalResidueGraphRightSubwordStep31 S ((J).push Y Z p a) (U.map (J))
        (originalResidueGraphFindRightSubword31 S (U.map (J))) = _
    exact (congrArg (originalResidueGraphRightSubwordStep31 S ((J).push Y Z p a) (U.map (J))) ih).trans rfl

#print axioms originalResidueGraphRightSubword_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
