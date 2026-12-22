import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSubwordFlag31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightZeroExtendTerms31

/-! Actual raw extension is zero whenever a literal original graph
word has a left vertex. This covers left vertices even at an
internal slot of a right-to-right word. -/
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

variable {r n : ℤ}

theorem originalResidueGraphRightZeroExtendTerms_notAllRight31
    (f : TermsAt (D) r) {x y : Unit ⊕ S.supported.Obj}
    (W : Table.Walk (G) x y) (h : W.deg+r=n)
    (hW : originalResidueGraphRightWordFlag31 S W=false) :
    originalResidueGraphRightZeroExtendTerms31 S f W h = 0 := by
  cases x with
  | inl i => rfl
  | inr X =>
    cases y with
    | inl j => rfl
    | inr Y =>
      exact (congrArg (originalResidueGraphRightSubwordValue31 S f W h)
        (originalResidueGraphRightSubword_none31 S W hW)).trans rfl

#print axioms originalResidueGraphRightZeroExtendTerms_notAllRight31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
