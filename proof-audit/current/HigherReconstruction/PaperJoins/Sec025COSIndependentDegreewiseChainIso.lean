import HigherReconstruction.PaperJoins.Sec025COSIndependentNormalizedDegreeEta
import HigherReconstruction.PaperJoins.Sec025COSIndependentExternalDifferential
import HigherReconstruction.PaperJoins.Sec025OriginalCobarDGCategory

/-! Final degreewise consumption of the independently calculated external
operator and the original integral quotient chart. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private abbrev docPiece39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :=
  (actualCOSOuterIntegerSlice39 k H g i j n).map (actualCOSRelationSpan39 W i j).mkQ

theorem actualCOSDocumentedOmegaQuot_degree39 (W : Objectwise H g u m) (i j : O) (n : ℤ)
    (x : docPiece39 W i j n) :
    actualCOSDocumentedOmegaQuot39 W i j x.val ∈ docPiece39 W i j (n+1) := by
  let E := actualCOSIndependentUQuotientEquiv39 W i j
  let q := actualCOSDocumentedOmegaQuot39 W i j
  have hx : E x.val ∈ originalCobarSlice21 W i j n := by
    exact (SetLike.ext_iff.mp (actualCOSOuterQuotInteger_read39 W i j n) (E x.val)).mp ⟨x.val,x.property,rfl⟩
  have h := (originalCobarQuotD_certificate21 W i j).2.2.2 n (E x.val) hx
  have hy : E (q x.val) ∈ originalCobarSlice21 W i j (n+1) := by
    change (actualCOSIndependentUQuotientEquiv39 W i j) (actualCOSDocumentedOmegaQuot39 W i j x.val) ∈ _
    rw [actualCOSDocumentedOmegaQuot_sameQ39]
    exact h
  obtain ⟨z,hz,eq⟩ := (SetLike.ext_iff.mp (actualCOSOuterQuotInteger_read39 W i j (n+1)) (E (q x.val))).mpr hy
  have he : z=q x.val := E.injective eq
  exact he ▸ hz

def actualCOSDocumentedOmegaDegree39 (W : Objectwise H g u m) (i j : O) (n : ℤ) :
    docPiece39 W i j n →ₗ[k] docPiece39 W i j (n+1) :=
  ((actualCOSDocumentedOmegaQuot39 W i j).comp (docPiece39 W i j n).subtype).codRestrict _
    (actualCOSDocumentedOmegaQuot_degree39 W i j n)

/-- On the SAME two genuine integral Hom complexes, the documented
external n→n+1 operation goes to the canonical native q, not a differential
chosen by an unspecified comparison. The component is already a linear
equivalence (the inverse identity follows immediately). -/
theorem actualCOSDocumentedOmegaDegree_sameNative39 (W : Objectwise H g u m) (i j : O) (n : ℤ)
    (x : docPiece39 W i j n) :
    (actualCOSNativeToDocumentedUSlice39 W i j (n+1)).symm
        (actualCOSDocumentedOmegaDegree39 W i j n x) =
      (originalCobarCochain21 W i j).d n ((actualCOSNativeToDocumentedUSlice39 W i j n).symm x) := by
  apply Subtype.ext
  exact actualCOSDocumentedOmegaQuot_sameQ39 W i j x.val

/-- The independent exterior differential squares to zero on these original
Homs by the same chart and the already verified q²; no extra axiom. -/
def actualCOSDocumentedCochain39 (W : Objectwise H g u m) (i j : O) : DiagonalTower.Cochain k where
  X n := docPiece39 W i j n
  d := actualCOSDocumentedOmegaDegree39 W i j
  dd n x := by
    apply (actualCOSNativeToDocumentedUSlice39 W i j ((n+1)+1)).symm.injective
    rw [map_zero,actualCOSDocumentedOmegaDegree_sameNative39,
      actualCOSDocumentedOmegaDegree_sameNative39]
    exact (originalCobarCochain21 W i j).dd n _

#print axioms actualCOSDocumentedOmegaDegree_sameNative39
#print axioms actualCOSDocumentedCochain39
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end