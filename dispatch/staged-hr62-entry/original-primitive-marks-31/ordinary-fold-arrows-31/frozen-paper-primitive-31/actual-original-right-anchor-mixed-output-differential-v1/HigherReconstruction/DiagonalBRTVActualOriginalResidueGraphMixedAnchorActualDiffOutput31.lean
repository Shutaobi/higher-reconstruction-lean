import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphMixedAnchorOutputDifferential31
import HigherReconstruction.DiagonalWalkRawDiff31

/-! Use the frozen actual raw Hochschild differential on this
same mixed anchor. Only its output differential cancels;
the entire original RHS of native faces is retained. -/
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

theorem originalResidueGraphMixedAnchorRawDiff_output_cancel31 {B : S.supported.Obj}
    (f : RawTerms31 (G) r) (P : Table.Walk (G) (.inl ()) (.inl ()))
    (b : ((D).hom B (K₀)).X q) (U : Table.Walk (D) Y B)
    (h : (originalResidueGraphInsertedRightPrefix31 S P b U).deg+r=n) :
    let W := originalResidueGraphInsertedRightPrefix31 S P b U
    let hR : W.deg+r+1=n+1 := congrArg (·+1) h
    let hD : W.deg+(r+1)=n+1 := (add_assoc W.deg r 1).symm.trans hR
    let d₀ := ((G).hom (.inr Y) (.inl ())).d n
    d₀ (originalResidueGraphMixedAnchorValue31 S (rawCoeff31 f) P b U h) +
        originalResidueGraphMixedAnchorValue31 S (rawCoeff31 (rawDiff31 (G) r f)) P b U hD =
      twist (P.deg+r) (-rhs (rawCoeff31 f) W hR) := by
  intro W hR hD d₀
  let t₀ := P.deg+r
  let y := d₀ (rawCoeff31 f W h)
  let R₀ := rhs (rawCoeff31 f) W hR
  let z := d₀ (originalResidueGraphMixedAnchorValue31 S (rawCoeff31 f) P b U h)
  have eRaw : rawCoeff31 (rawDiff31 (G) r f) W hD = y-R₀ := rawDiff31_read W h f
  have eSign : P.deg+(r+1)-1=t₀ := by dsimp only [t₀]; ring
  have eV : originalResidueGraphMixedAnchorValue31 S (rawCoeff31 (rawDiff31 (G) r f)) P b U hD =
      twist t₀ (y-R₀) := by
    change twist (P.deg+(r+1)-1) (rawCoeff31 (rawDiff31 (G) r f) W hD) = _
    rw [eSign,eRaw]
  have ePair : z+twist t₀ y=0 :=
    originalResidueGraphMixedAnchorOutput_cancel31 S (rawCoeff31 f) P b U h
  have eSub : twist t₀ (y-R₀)=twist t₀ y-twist t₀ R₀ := by
    by_cases ht : t₀%2=0
    · simp only [twist,if_pos ht]
    · simp only [twist,if_neg ht]
      abel
  have eNeg : -(twist t₀ R₀)=twist t₀ (-R₀) := by
    by_cases ht : t₀%2=0 <;> simp [twist,ht]
  calc
    _ = z+twist t₀ (y-R₀) := congrArg (fun w => z+w) eV
    _ = (z+twist t₀ y)-twist t₀ R₀ := by rw [eSub,add_sub_assoc]
    _ = -(twist t₀ R₀) := by rw [ePair,zero_sub]
    _ = _ := eNeg

#print axioms originalResidueGraphMixedAnchorRawDiff_output_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
