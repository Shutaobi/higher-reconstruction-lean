import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamGapSignedFaces31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLastAnchorSignedFollowing31
import HigherReconstruction.DiagonalWalkSignedNeighborRows31

/-! The actual ordered seam-facing row list, excluding the separately
specified left boundary of its first anchor. At a cons step the
same native a/V/P/U supplies the outgoing right row and the
incoming left row of the next anchor. No other face is included. -/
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

theorem originalResidueGraphSeamFaceAdvance_grade31
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+r=n) :
    (originalResidueGraphAdvanceLeftAnchor31 S P a).deg+V.deg+U.deg+r=n := by
  rw [originalResidueGraphAdvanceLeftAnchor_deg31]
  rw [deg_cons] at h
  omega

def originalResidueGraphSeamFaceTailRows31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) Y (K₀)) (h : P.deg+V.deg+U.deg+r=n) :
    ((G).hom (.inr Y) (.inl ())).X n ×
      List (((G).hom (.inr Y) (.inl ())).X n × ((G).hom (.inr Y) (.inl ())).X n) :=
  Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (_ : P.deg+v.deg+U.deg+r=n), ((G).hom (.inr Y) (.inl ())).X n ×
        List (((G).hom (.inr Y) (.inl ())).X n × ((G).hom (.inr Y) (.inl ())).X n))
    (fun P h => (originalResidueGraphLastAnchorSignedFollowing31 S f P U
      (by simpa only [deg_nil,add_zero] using h),[]))
    (fun {_ _ p} a v ih P h =>
      let B := originalResidueGraphSeamGapSignedFaces31 S f a v P U h
      let T := ih (originalResidueGraphAdvanceLeftAnchor31 S P a)
        (originalResidueGraphSeamFaceAdvance_grade31 S a v P U h)
      (B.2,(B.1,T.1)::T.2))
    V P h

theorem originalResidueGraphSeamFaceTailRows_firstGap31 (f : TermsAt (G) r)
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+r=n)
    (l : ((G).hom (.inr Y) (.inl ())).X n) :
    let B := originalResidueGraphSeamGapSignedFaces31 S f a V P U h
    let T := originalResidueGraphSeamFaceTailRows31 S f V
      (originalResidueGraphAdvanceLeftAnchor31 S P a) U (originalResidueGraphSeamFaceAdvance_grade31 S a V P U h)
    let W := originalResidueGraphSeamFaceTailRows31 S f (Table.Walk.cons (p:=p) a V) P U h
    nativeSeamNeighborRows31 (l,W.1) W.2 =
      (B.1+B.2)::nativeSeamNeighborRows31 (B.1,T.1) T.2 := rfl

theorem originalResidueGraphSeamFaceTailRows_length31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) Y (K₀)) (h : P.deg+V.deg+U.deg+r=n) :
    (originalResidueGraphSeamFaceTailRows31 S f V P U h).2.length=nativeHochWalkLength31 V := by
  refine Table.Walk.rec (motive:=fun z v => ∀ (P : Table.Walk (G) (.inl z) (.inl ()))
      (h : P.deg+v.deg+U.deg+r=n),
    (originalResidueGraphSeamFaceTailRows31 S f v P U h).2.length=nativeHochWalkLength31 v)
    (fun _ _ => rfl) ?_ V P h
  intro y₀ z₀ p₀ a v ih P₀ h₀
  let Q := originalResidueGraphAdvanceLeftAnchor31 S P₀ a
  let h₁ := originalResidueGraphSeamFaceAdvance_grade31 S a v P₀ U h₀
  calc
    _ = (originalResidueGraphSeamFaceTailRows31 S f v Q U h₁).2.length+1 := rfl
    _ = nativeHochWalkLength31 v+1 := congrArg (·+1) (ih Q h₁)
    _ = _ := by rw [nativeHochWalkLength_cons31]

#print axioms originalResidueGraphSeamFaceTailRows31
#print axioms originalResidueGraphSeamFaceTailRows_firstGap31
#print axioms originalResidueGraphSeamFaceTailRows_length31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
