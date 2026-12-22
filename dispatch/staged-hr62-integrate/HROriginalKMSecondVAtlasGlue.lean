import HROriginalKMSecondVAtlasNativeTriple

/-!
The actual five original v-side second pivots, with literal pair
principal opens and native triple transitions, give a Scheme.
Every chart is open, the charts cover, and each overlap is the
real marked ratio intersection. This is not yet the comparison
with the sixteen original standard frames or with the sixth u-chart.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasGlue

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalSecondVAtlasPairs HROriginalSecondVAtlasNativeTriple HROriginalSecondPivotSpec
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] vAtlasF_open

def vOriginalGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := Fin 5
      U := vAtlasChart K
      V := fun ij => vAtlasPair K ij.1 ij.2
      f := vAtlasF K
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := vAtlasF_id_iso K
      t := vAtlasT K
      t_id := vAtlasT_id K
      t' := nativeVTripleTransition K
      t_fac := nativeVTripleTransition_fac K
      cocycle := nativeVTripleTransition_cocycle K }
  f_open := vAtlasF_open K

abbrev vOriginalGlued : Scheme.{u} := (vOriginalGlueData K).glued

def vOriginalIncl (i : Fin 5) : vAtlasChart K i ⟶ vOriginalGlued K :=
  (vOriginalGlueData K).ι i

theorem vOriginalIncl_open (i : Fin 5) : IsOpenImmersion (vOriginalIncl K i) :=
  (vOriginalGlueData K).ι_isOpenImmersion i

theorem vOriginalCover (x : vOriginalGlued K) :
    ∃ (i : Fin 5) (y : vAtlasChart K i), (vOriginalIncl K i).base y = x :=
  (vOriginalGlueData K).ι_jointly_surjective x

theorem vOriginalPairPullback (i j : Fin 5) :
    IsPullback (vAtlasF K i j) (vAtlasT K i j ≫ vAtlasF K j i) (vOriginalIncl K i) (vOriginalIncl K j) :=
  ⟨((vOriginalGlueData K).vPullbackCone i j).condition,
    ⟨(vOriginalGlueData K).vPullbackConeIsLimit i j⟩⟩

def vOriginalToOld : vOriginalGlued K ⟶ Spec (.of (OldVChart K)) := by
  fapply Multicoequalizer.desc
  · exact fun i => pivotToV K i
  rintro ⟨i, j⟩
  change vAtlasF K i j ≫ pivotToV K i = (vAtlasT K i j ≫ vAtlasF K j i) ≫ pivotToV K j
  rw [Category.assoc]
  exact (vAtlasT_same_oldV K i j).symm

theorem vOriginalToOld_reads (i : Fin 5) :
    vOriginalIncl K i ≫ vOriginalToOld K = pivotToV K i := by
  rw [vOriginalIncl, vOriginalToOld]
  apply Multicoequalizer.π_desc

#print axioms vOriginalGlueData
#print axioms vOriginalIncl_open
#print axioms vOriginalCover
#print axioms vOriginalPairPullback
#print axioms vOriginalToOld_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondVAtlasGlue
