import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFaceTailRows31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorEndPrefix31

/-! Read the exact neighboring sums and final boundary of the
actual seam-facing list. Only the verified native adjacent pair
is used to kill a gap. Every subsequent row has exactly the
same advanced prefix and unchanged right suffix. -/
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

theorem originalResidueGraphSeamFaceTailRows_gaps_zero31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) Y (K₀)) (h : P.deg+V.deg+U.deg+r=n)
    (l : ((G).hom (.inr Y) (.inl ())).X n) :
    let T := originalResidueGraphSeamFaceTailRows31 S f V P U h
    (nativeSeamNeighborRows31 (l,T.1) T.2).sum=0 := by
  refine Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (h : P.deg+v.deg+U.deg+r=n) (l : ((G).hom (.inr Y) (.inl ())).X n),
    let T := originalResidueGraphSeamFaceTailRows31 S f v P U h
    (nativeSeamNeighborRows31 (l,T.1) T.2).sum=0)
    (fun _ _ _ => rfl) ?_ V P h l
  intro y₀ z₀ p₀ a v ih P₀ h₀ l₀
  let B := originalResidueGraphSeamGapSignedFaces31 S f a v P₀ U h₀
  let Q := originalResidueGraphAdvanceLeftAnchor31 S P₀ a
  let h₁ := originalResidueGraphSeamFaceAdvance_grade31 S a v P₀ U h₀
  let T := originalResidueGraphSeamFaceTailRows31 S f v Q U h₁
  have eB : B.1+B.2=0 := originalResidueGraphSeamGapSignedFaces_sum_zero31 S f a v P₀ U h₀
  have eT : (nativeSeamNeighborRows31 (B.1,T.1) T.2).sum=0 := ih Q h₁ B.1
  change (B.1+B.2)+(nativeSeamNeighborRows31 (B.1,T.1) T.2).sum = 0
  exact (congrArg₂ (fun x y : ((G).hom (.inr Y) (.inl ())).X n => x+y) eB eT).trans (zero_add 0)

theorem originalResidueGraphSeamFaceEndPrefix_grade31
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) Y (K₀)) (h : P.deg+V.deg+U.deg+r=n) :
    (originalResidueGraphLeftAnchorEndPrefix31 S V P).deg+U.deg+r=n := by
  rw [originalResidueGraphLeftAnchorEndPrefix_deg31,h]

private theorem originalResidueGraphLastAnchorSignedFollowing_prefix_congr31
    (f : TermsAt (G) r) (U : Table.Walk (D) Y (K₀))
    {P Q : Table.Walk (G) (.inl ()) (.inl ())} {hP : P.deg+U.deg+r=n}
    {hQ : Q.deg+U.deg+r=n} (e : P=Q) :
    originalResidueGraphLastAnchorSignedFollowing31 S f P U hP =
      originalResidueGraphLastAnchorSignedFollowing31 S f Q U hQ := by
  subst Q
  rfl

theorem originalResidueGraphSeamFaceTailRows_last31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) Y (K₀)) (h : P.deg+V.deg+U.deg+r=n)
    (l : ((G).hom (.inr Y) (.inl ())).X n) :
    let T := originalResidueGraphSeamFaceTailRows31 S f V P U h
    (nativeSeamLastRow31 (l,T.1) T.2).2 =
      originalResidueGraphLastAnchorSignedFollowing31 S f (originalResidueGraphLeftAnchorEndPrefix31 S V P) U
        (originalResidueGraphSeamFaceEndPrefix_grade31 S V P U h) := by
  refine Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (h : P.deg+v.deg+U.deg+r=n) (l : ((G).hom (.inr Y) (.inl ())).X n),
    let T := originalResidueGraphSeamFaceTailRows31 S f v P U h
    (nativeSeamLastRow31 (l,T.1) T.2).2 =
      originalResidueGraphLastAnchorSignedFollowing31 S f (originalResidueGraphLeftAnchorEndPrefix31 S v P) U
        (originalResidueGraphSeamFaceEndPrefix_grade31 S v P U h)) ?_ ?_ V P h l
  · intro P₀ h₀ l₀
    have h₁ : P₀.deg+U.deg+r=n := by simpa only [deg_nil,add_zero] using h₀
    change originalResidueGraphLastAnchorSignedFollowing31 S f P₀ U h₁ = _
    exact originalResidueGraphLastAnchorSignedFollowing_prefix_congr31 S f U
      (originalResidueGraphLeftAnchorEndPrefix_nil31 S P₀).symm
  · intro y₀ z₀ p₀ a v ih P₀ h₀ l₀
    let B := originalResidueGraphSeamGapSignedFaces31 S f a v P₀ U h₀
    let Q := originalResidueGraphAdvanceLeftAnchor31 S P₀ a
    let h₁ := originalResidueGraphSeamFaceAdvance_grade31 S a v P₀ U h₀
    exact (ih Q h₁ B.1).trans (originalResidueGraphLastAnchorSignedFollowing_prefix_congr31 S f U
      (originalResidueGraphLeftAnchorEndPrefix_advance31 S a v P₀))

#print axioms originalResidueGraphSeamFaceTailRows_gaps_zero31
#print axioms originalResidueGraphSeamFaceTailRows_last31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
