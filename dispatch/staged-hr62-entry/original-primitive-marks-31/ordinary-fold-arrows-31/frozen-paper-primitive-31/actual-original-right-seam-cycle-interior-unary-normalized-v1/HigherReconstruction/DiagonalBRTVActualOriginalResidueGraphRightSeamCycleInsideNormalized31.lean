import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSeamCycleInsideScalar31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixUnaryCoeff31

/-! The signed unary contribution of the actual supplied graph
cocycle, evaluated by its native normalized-slot coefficient map.
This is an evaluation of one contribution, not the cocycle
differential equation restricted to just one summand. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u v
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphInside_twistSigned31 {A : Type v} [AddCommGroup A]
    (t l : ℤ) (x : A) :
    twist t (-twist l x) = -twist l (twist t x) := by
  by_cases ht : t % 2=0 <;> by_cases hl : l % 2=0 <;> simp [twist,ht,hl]

theorem originalResidueGraphRightSeam_cycleInsideNormalized31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    let a := nativeHochWalkSlotAt31 U i
    let A := originalResidueGraphInsertedRightPrefix31 S V b P
    let B := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    ∀ h : B.headWord.deg+(B.degree-1+B.tailWord.deg)+r+1=n,
      let h' := (originalResidueGraphRightSeam_cycleInsideDegree31 S V b P U i r).symm.trans h
      ∃ E : (S.supported.dg.hom a.sourceLabel a.targetLabel).X (a.degree+1) →ₗ[k]
          ((G).hom (.inr Y) (.inl ())).X n,
        (∀ x, E x = twist (V.deg+r-1)
          (Slot ζ.terms B.headWord B.tailWord (p:=a.degree+1) (n:=n) h'
            ((Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1) x))) ∧
        twist (V.deg+r-1) (inside (p:=B.degree) (n:=n) ζ.terms B.headWord B.letter B.tailWord h) =
          -twist (B.headWord.deg+r) (E ((S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter)) := by
  intro a A B h h'
  let f : multilinearTerms31 (G) r := actualWalkTerm31 ζ.terms ζ.linear
  have hf : @Eq (TermsAt (G) r) (rawCoeff31 f.val) ζ.terms := rawCoeff_rawOfTerms31 ζ.terms
  obtain ⟨E,hE,_⟩ := originalResidueGraphOffAnchor_unaryCoeffRead31 S f V b P U i h'
  have hr (x : (S.supported.dg.hom a.sourceLabel a.targetLabel).X (a.degree+1)) :
      E x = twist (V.deg+r-1)
        (Slot ζ.terms B.headWord B.tailWord (p:=a.degree+1) (n:=n) h'
          ((Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1) x)) :=
    (hE x).trans (congrArg (fun e : TermsAt (G) r => twist (V.deg+r-1)
      (Slot e B.headWord B.tailWord (p:=a.degree+1) (n:=n) h'
        ((Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1) x))) hf)
  refine ⟨E,hr,?_⟩
  let x := (S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter
  let y := Slot ζ.terms B.headWord B.tailWord (p:=a.degree+1) (n:=n) h'
    ((Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1) x)
  have he : inside (p:=B.degree) (n:=n) ζ.terms B.headWord B.letter B.tailWord h =
      -twist (B.headWord.deg+r) y :=
    originalResidueGraphRightSeam_cycleInsideScalar31 S ζ V b P U i h
  calc
    _ = twist (V.deg+r-1) (-twist (B.headWord.deg+r) y) := congrArg (twist (V.deg+r-1)) he
    _ = -twist (B.headWord.deg+r) (twist (V.deg+r-1) y) :=
      originalResidueGraphInside_twistSigned31 _ _ _
    _ = _ := congrArg (fun a => -twist (B.headWord.deg+r) a) (hr x).symm

#print axioms originalResidueGraphRightSeam_cycleInsideNormalized31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
