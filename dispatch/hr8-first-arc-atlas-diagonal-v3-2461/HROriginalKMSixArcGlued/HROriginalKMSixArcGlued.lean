import HROriginalKMSixArcGlueDiagonal

/-! The Scheme constructed by gluing the six actual chart base
changes along the actual pair and triple restrictions already
established for the fixed old atlas. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcGlued

open HROriginalKMSixArcGlueTriple HROriginalKMSixArcGlueDiagonal
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K)

attribute [local instance] arcSixF_open

def originalSixArcGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} (Option (Fin 5))
      U := fun a => arcSixChart K t a.down
      V := fun ab => arcSixPair K t ab.1.down ab.2.down
      f := fun a b => arcSixF K t a.down b.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun a => arcSixF_diag_iso K t a.down
      t := fun a b => arcSixT K t a.down b.down
      t_id := fun a => arcSixT_id K t a.down
      t' := fun a b d => arcSixTripleTransition K t a.down b.down d.down
      t_fac := fun a b d => arcSixTripleTransition_fac K t a.down b.down d.down
      cocycle := fun a b d => arcSixTripleTransition_cocycle K t a.down b.down d.down }
  f_open := fun a b => arcSixF_open K t a.down b.down

abbrev originalSixArcGlued : Scheme.{u} := (originalSixArcGlueData K t).glued

def originalSixArcIncl (a : Option (Fin 5)) : arcSixChart K t a ⟶ originalSixArcGlued K t :=
  (originalSixArcGlueData K t).ι (ULift.up a)

theorem originalSixArcIncl_open (a : Option (Fin 5)) : IsOpenImmersion (originalSixArcIncl K t a) :=
  (originalSixArcGlueData K t).ι_isOpenImmersion (ULift.up a)

theorem originalSixArcCover (x : originalSixArcGlued K t) :
    ∃ (a : Option (Fin 5)) (y : arcSixChart K t a), (originalSixArcIncl K t a).base y = x := by
  obtain ⟨a, y, h⟩ := (originalSixArcGlueData K t).ι_jointly_surjective x
  exact ⟨a.down, y, h⟩

theorem originalSixArcPairPullbackInGlued (a b : Option (Fin 5)) :
    IsPullback (arcSixF K t a b) (arcSixT K t a b ≫ arcSixF K t b a)
      (originalSixArcIncl K t a) (originalSixArcIncl K t b) :=
  ⟨⟨((originalSixArcGlueData K t).vPullbackCone (ULift.up a) (ULift.up b)).condition⟩,
    ⟨(originalSixArcGlueData K t).vPullbackConeIsLimit (ULift.up a) (ULift.up b)⟩⟩

#print axioms originalSixArcGlueData
#print axioms originalSixArcIncl_open
#print axioms originalSixArcCover
#print axioms originalSixArcPairPullbackInGlued

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcGlued
