import D5ActualOriginalKarMarkedChoice
import D5ActualOriginalOldSameUEndDegreeOneCohomology
import D5ActualSameOrdinaryQuotientSectionFromHeartProjectivity
import D5ActualSameTStructureTriangleMiddleBounds

/-!
# The single selected old U: marked CBH and ordinary degree one

The named geometric inputs are separate: Karmazyn §4.3 and Theorem
3.3(1) / Van den Bergh §3.2 for the one chosen degree-zero projective
object, and Karmazyn Proposition 4.15 for its marked opposite CBH
presentation. The ordinary U is the image under the coherent-module
inclusion, not a second chosen sheaf. The internal proof constructs
the old quotient section from projectivity; it does not assume it.

The actual coherent inclusion, the distinguished triangles of their
degree-zero short exact sequences (Stacks 0152), the actual perverse
heart, and the published selected object remain explicit inputs.
This is not a construction of these inputs, a result for arbitrary
sheaves from the published theorems, or a native derived H¹ theorem.
-/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer Moment.Transfer.Extending Moment.Transfer.GeometryMap.Reduction
universe u ua va uc vc uh vh

variable (K : Type u) [Field K] [CharZero K]
variable {A : Type ua} [Category.{va} A]
variable {C : Type uc} [Category.{vc} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {H : Type uh} [Category.{vh} H]

/-- The literal old SES has a coherent middle and the exact degree-zero
triangle. Both original arrows are read through the same comparison;
neither a split nor an element of an Ext-vanishing type is data. -/
abbrev NativeD5OriginalOldCoherentTriangleRead
    (F : A ⥤ (independentOldRawScheme K).Modules) (I : A ⥤ C) (B : A) : Prop :=
  ∀ S : NativeActualModuleSelfExtension (F.obj B),
    ∃ (M : A) (i : B ⟶ M) (q : M ⟶ B) (w : F.obj M ≅ S.middle)
      (d : I.obj B ⟶ (I.obj B)⟦(1 : ℤ)⟧),
      F.map i ≫ w.hom = S.inclusion ∧
        w.hom ≫ S.quotient = F.map q ∧
          Triangle.mk (I.map i) (I.map q) d ∈ distTriang C

variable (F : A ⥤ (independentOldRawScheme K).Modules)
variable (I : A ⥤ C) (hI : I.FullyFaithful)
variable (t : TStructure C) (J : H ⥤ C) (hJ : J.FullyFaithful)
variable (bounds : ∀ Z : H, t.le 0 (J.obj Z) ∧ t.ge 0 (J.obj Z))
variable (heartImage : ∀ X : C, t.le 0 X → t.ge 0 X →
  ∃ N : H, Nonempty (J.obj N ≅ X))
variable (B : A) (P : H) (place : J.obj P ≅ I.obj B) (projective : Projective P)
variable (coherentTriangle : NativeD5OriginalOldCoherentTriangleRead K F I B)

include hI hJ bounds heartImage place projective coherentTriangle

theorem nativeD5OriginalOldSameUExt_splits_of_selected_projective
    (S : NativeActualModuleSelfExtension (F.obj B)) : S.Splits := by
  obtain ⟨M, i, q, w, d, _hi, hq, hT⟩ := coherentTriangle S
  let T : Triangle C := Triangle.mk (I.map i) (I.map q) d
  have ht : T ∈ distTriang C := hT
  have hb : t.le 0 (I.obj B) ∧ t.ge 0 (I.obj B) :=
    ⟨(t.le 0).prop_of_iso place (bounds P).1, (t.ge 0).prop_of_iso place (bounds P).2⟩
  have hm : t.le 0 (I.obj M) ∧ t.ge 0 (I.obj M) :=
    sameTStructure_triangle_middle_zero_bounds t T ht hb hb
  obtain ⟨N, ⟨middle⟩⟩ := heartImage (I.obj M) hm.1 hm.2
  obtain ⟨s, hs⟩ := sameOrdinaryQuotient_hasSection_of_heart_projective
    I hI t J hJ bounds projective place middle i q d hT
  change ∃ j : F.obj B ⟶ S.middle, j ≫ S.quotient = 𝟙 (F.obj B)
  refine ⟨F.map s ≫ w.hom, ?_⟩
  calc
    _ = F.map s ≫ F.map q := by rw [Category.assoc, hq]
    _ = F.map (s ≫ q) := (F.map_comp s q).symm
    _ = 𝟙 (F.obj B) := by rw [hs, F.map_id]

/-- The actual 5012 presentation/mark and the actual 7518 degree one
conclusion are on exactly one U and its pinned native transport. -/
theorem nativeD5OriginalOldSameU_selected_marked_degreeOne
    (mark : NativeActualOriginalKarMarkedChoice (F.obj B)) :
    let U := F.obj B
    let T := NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
    letI := nativeActualOldCartanEndAlgebra U
    Universal mark.actualOrdinaryDiagram ∧
      mark.actualOrdinaryDiagram.E none = mark.projection ≫ mark.unit ∧
      Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T 0) := by
  have split (S : NativeActualModuleSelfExtension (F.obj B)) : S.Splits :=
    nativeD5OriginalOldSameUExt_splits_of_selected_projective
      K F I hI t J hJ bounds heartImage B P place projective coherentTriangle S
  exact ⟨mark.actualOrdinaryDiagram_universal, mark.actualOrdinaryDiagram_reads_free,
    nativeD5OriginalOldSameUEnd_degreeOneCohomology_of_Karmazyn_Theorem_3_3_1 K (F.obj B) split⟩

#print axioms NativeD5OriginalOldCoherentTriangleRead
#print axioms nativeD5OriginalOldSameUExt_splits_of_selected_projective
#print axioms nativeD5OriginalOldSameU_selected_marked_degreeOne
end HigherReconstruction.D5ActualAffine
end
