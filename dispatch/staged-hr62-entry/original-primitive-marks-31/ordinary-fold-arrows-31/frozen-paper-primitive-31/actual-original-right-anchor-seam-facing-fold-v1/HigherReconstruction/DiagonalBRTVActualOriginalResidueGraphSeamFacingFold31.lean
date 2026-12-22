import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFaceTailRowsReads31
import HigherReconstruction.DiagonalWalkSignedNeighborRowsFold31

/-! Instantiate the finite fold on the actual original seam-facing
row list. The initial left entry has not yet been specialized.
Only the checked actual consecutive anchors cancel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "I" => Table.Graph.left (F)
local notation "D" => S.supported.dg

theorem originalResidueGraphSeamFacingFold31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) Y (K₀)) (h : P.deg+V.deg+U.deg+r=n)
    (l : ((G).hom (.inr Y) (.inl ())).X n) :
    let T := originalResidueGraphSeamFaceTailRows31 S f V P U h
    (((l,T.1)::T.2).map (fun z => z.1+z.2)).sum =
      l+originalResidueGraphLastAnchorSignedFollowing31 S f (originalResidueGraphLeftAnchorEndPrefix31 S V P) U
        (originalResidueGraphSeamFaceEndPrefix_grade31 S V P U h) := by
  intro T
  have eG : (nativeSeamNeighborRows31 (l,T.1) T.2).sum=0 :=
    originalResidueGraphSeamFaceTailRows_gaps_zero31 S f V P U h l
  have eL : (nativeSeamLastRow31 (l,T.1) T.2).2 =
      originalResidueGraphLastAnchorSignedFollowing31 S f (originalResidueGraphLeftAnchorEndPrefix31 S V P) U
        (originalResidueGraphSeamFaceEndPrefix_grade31 S V P U h) :=
    originalResidueGraphSeamFaceTailRows_last31 S f V P U h l
  calc
    _ = l+(nativeSeamNeighborRows31 (l,T.1) T.2).sum+(nativeSeamLastRow31 (l,T.1) T.2).2 :=
      nativeSeamSignedNeighborFold31 (l,T.1) T.2
    _ = _ := by rw [eG,eL,add_zero]

#print axioms originalResidueGraphSeamFacingFold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
