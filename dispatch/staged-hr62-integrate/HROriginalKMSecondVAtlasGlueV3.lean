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
    { J := ULift.{u} (Fin 5)
      U := fun i => vAtlasChart K i.down
      V := fun ij => vAtlasPair K ij.1.down ij.2.down
      f := fun i j => vAtlasF K i.down j.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun i => vAtlasF_id_iso K i.down
      t := fun i j => vAtlasT K i.down j.down
      t_id := fun i => vAtlasT_id K i.down
      t' := fun i j k => nativeVTripleTransition K i.down j.down k.down
      t_fac := fun i j k => nativeVTripleTransition_fac K i.down j.down k.down
      cocycle := fun i j k => nativeVTripleTransition_cocycle K i.down j.down k.down }
  f_open := fun i j => vAtlasF_open K i.down j.down

abbrev vOriginalGlued : Scheme.{u} := (vOriginalGlueData K).glued

def vOriginalIncl (i : Fin 5) : vAtlasChart K i ⟶ vOriginalGlued K :=
  (vOriginalGlueData K).ι (ULift.up i)

theorem vOriginalIncl_open (i : Fin 5) : IsOpenImmersion (vOriginalIncl K i) :=
  (vOriginalGlueData K).ι_isOpenImmersion (ULift.up i)

theorem vOriginalCover (x : vOriginalGlued K) :
    ∃ (i : Fin 5) (y : vAtlasChart K i), (vOriginalIncl K i).base y = x := by
  obtain ⟨i, y, h⟩ := (vOriginalGlueData K).ι_jointly_surjective x
  exact ⟨i.down, y, h⟩

theorem vOriginalPairPullback (i j : Fin 5) :
    IsPullback (vAtlasF K i j) (vAtlasT K i j ≫ vAtlasF K j i) (vOriginalIncl K i) (vOriginalIncl K j) :=
  ⟨⟨((vOriginalGlueData K).vPullbackCone (ULift.up i) (ULift.up j)).condition⟩,
    ⟨(vOriginalGlueData K).vPullbackConeIsLimit (ULift.up i) (ULift.up j)⟩⟩

def vOriginalToOld : vOriginalGlued K ⟶ Spec (.of (OldVChart K)) := by
  fapply Multicoequalizer.desc
  · exact fun i => pivotToV K i.down
  rintro ⟨⟨i⟩, ⟨j⟩⟩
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
