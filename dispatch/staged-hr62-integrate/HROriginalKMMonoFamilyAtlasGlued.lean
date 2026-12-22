import HROriginalKMMonoFamilyAtlasCocycle
import HROriginalKMNativeGlueDescend

/-! Glue the independently specified old affine charts, rather than
a cover of an already known resolution. The resulting Scheme comes
with its own canonical map into the ambient witness and its native
open cover. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
open HROriginalKMNativeGlueDescend
universe u
variable {I : Type u} {A : Scheme.{u}} (D : MonoFamilyAtlas I A)

attribute [local instance] MonoFamilyAtlas.left_open

def MonoFamilyAtlas.glueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := I
      U := D.U
      V := fun a => D.V a.1 a.2
      f := D.left
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := D.left_self_iso
      t := D.swap
      t_id := D.swap_self
      t' := D.shiftTriple
      t_fac := D.shiftTriple_snd
      cocycle := D.shiftTriple_cocycle }
  f_open := D.left_open

abbrev MonoFamilyAtlas.glued : Scheme.{u} := D.glueData.glued

def MonoFamilyAtlas.gluedIncl (a : I) : D.U a ⟶ D.glued := D.glueData.ι a

theorem MonoFamilyAtlas.gluedIncl_open (a : I) : IsOpenImmersion (D.gluedIncl a) :=
  D.glueData.ι_isOpenImmersion a

def MonoFamilyAtlas.gluedCover : Scheme.OpenCover.{u} D.glued :=
  Scheme.Cover.mkOfCovers I D.U D.gluedIncl D.glueData.ι_jointly_surjective D.gluedIncl_open

theorem MonoFamilyAtlas.gluedPair (a b : I) :
    IsPullback (D.left a b) (D.right a b) (D.gluedIncl a) (D.gluedIncl b) := by
  rw [← D.swap_left a b]
  exact ⟨⟨(D.glueData.vPullbackCone a b).condition⟩, ⟨D.glueData.vPullbackConeIsLimit a b⟩⟩

private theorem glueToAmbient_compat (a b : I) :
    D.left a b ≫ D.leg a = (D.swap a b ≫ D.left b a) ≫ D.leg b := by
  rw [D.swap_left]
  exact (D.pair a b).w

def MonoFamilyAtlas.gluedToAmbient : D.glued ⟶ A :=
  nativeGlueDescend D.glueData D.leg (glueToAmbient_compat D)

theorem MonoFamilyAtlas.gluedToAmbient_reads (a : I) :
    D.gluedIncl a ≫ D.gluedToAmbient = D.leg a :=
  nativeGlueDescend_reads D.glueData D.leg (glueToAmbient_compat D) a

#print axioms MonoFamilyAtlas.glueData
#print axioms MonoFamilyAtlas.gluedPair
#print axioms MonoFamilyAtlas.gluedToAmbient_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
