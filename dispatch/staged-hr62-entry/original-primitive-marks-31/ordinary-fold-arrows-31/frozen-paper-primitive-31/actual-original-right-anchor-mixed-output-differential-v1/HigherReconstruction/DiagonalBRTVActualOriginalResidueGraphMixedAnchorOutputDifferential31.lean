import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorRows31
import HigherReconstruction.DiagonalWalkRecursion

/-! Output differential at one actual mixed last anchor. The
word, its mixed endpoints and its input degrees are fixed.
The two signs differ only because the cochain degree rises
from r to r+1. No input face is used. -/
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

def originalResidueGraphMixedAnchorValue31 {B : S.supported.Obj}
    (f : TermsAt (G) r) (P : Table.Walk (G) (.inl ()) (.inl ()))
    (b : ((D).hom B (K₀)).X q) (U : Table.Walk (D) Y B)
    (h : (originalResidueGraphInsertedRightPrefix31 S P b U).deg+r=n) :
    ((G).hom (.inr Y) (.inl ())).X n :=
  twist (P.deg+r-1) (f (originalResidueGraphInsertedRightPrefix31 S P b U) h)

theorem originalResidueGraphMixedAnchorValue_grade31 {B : S.supported.Obj}
    (P : Table.Walk (G) (.inl ()) (.inl ())) (b : ((D).hom B (K₀)).X q)
    (U : Table.Walk (D) Y B)
    (h : P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+(Table.Walk.cons (L:=(D)) (p:=q) b U).deg+(r-1)=n) :
    (originalResidueGraphInsertedRightPrefix31 S P b U).deg+r=n := by
  rw [← originalResidueGraphLeftAnchorWord_mixedEnd31 S P b U,originalResidueGraphLeftAnchorWord_deg31]
  exact (show P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+(Table.Walk.cons (L:=(D)) (p:=q) b U).deg-1+r =
    P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+(Table.Walk.cons (L:=(D)) (p:=q) b U).deg+(r-1) by ring).trans h

theorem originalResidueGraphMixedAnchorValue_leftRow31 {B : S.supported.Obj}
    (f : TermsAt (G) r) (P : Table.Walk (G) (.inl ()) (.inl ()))
    (b : ((D).hom B (K₀)).X q) (U : Table.Walk (D) Y B)
    (h : P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+(Table.Walk.cons (L:=(D)) (p:=q) b U).deg+(r-1)=n) :
    originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ()) P
        (Table.Walk.cons (L:=(D)) (p:=q) b U) h =
      originalResidueGraphMixedAnchorValue31 S f P b U (originalResidueGraphMixedAnchorValue_grade31 S P b U h) :=
  congrArg (twist (P.deg+r-1))
    (term_congr f (originalResidueGraphLeftAnchorWord_mixedEnd31 S P b U))

theorem originalResidueGraphMixedAnchorOutput_cancel31 {B : S.supported.Obj}
    (f : TermsAt (G) r) (P : Table.Walk (G) (.inl ()) (.inl ()))
    (b : ((D).hom B (K₀)).X q) (U : Table.Walk (D) Y B)
    (h : (originalResidueGraphInsertedRightPrefix31 S P b U).deg+r=n) :
    let W := originalResidueGraphInsertedRightPrefix31 S P b U
    let d₀ := ((G).hom (.inr Y) (.inl ())).d n
    d₀ (originalResidueGraphMixedAnchorValue31 S f P b U h) +
      twist (P.deg+r) (d₀ (f W h)) = 0 := by
  intro W d₀
  let z := f W h
  let t₀ := P.deg+r-1
  have es : t₀+1=P.deg+r := by dsimp only [t₀]; ring
  have e := twist_succ t₀ (d₀ z)
  rw [es] at e
  calc
    _ = twist t₀ (d₀ z) + twist (P.deg+r) (d₀ z) :=
      congrArg (fun w : ((G).hom (.inr Y) (.inl ())).X (n+1) => w+twist (P.deg+r) (d₀ z))
        (twist_map d₀ t₀ z)
    _ = twist t₀ (d₀ z) + (-twist t₀ (d₀ z)) :=
      congrArg (fun w : ((G).hom (.inr Y) (.inl ())).X (n+1) => twist t₀ (d₀ z)+w) e
    _ = 0 := add_neg_cancel _

#print axioms originalResidueGraphMixedAnchorValue_grade31
#print axioms originalResidueGraphMixedAnchorValue_leftRow31
#print axioms originalResidueGraphMixedAnchorOutput_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
