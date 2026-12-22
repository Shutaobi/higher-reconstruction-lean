import HROriginalKMSixCompletedGlueDiagonal

/-! The Scheme constructed by gluing the six actual chart adic base
changes along the actual pair and triple restrictions already
established for the fixed old atlas. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedGlued

open HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedGlueDiagonal
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

attribute [local instance] completedSixF_open

def originalSixCompletedGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} (Option (Fin 5))
      U := fun a => completedSixChart K t i hi a.down
      V := fun ab => completedSixPair K t i hi ab.1.down ab.2.down
      f := fun a b => completedSixF K t i hi a.down b.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun a => completedSixF_diag_iso K t i hi a.down
      t := fun a b => completedSixT K t i hi a.down b.down
      t_id := fun a => completedSixT_id K t i hi a.down
      t' := fun a b d => completedSixTripleTransition K t i hi a.down b.down d.down
      t_fac := fun a b d => completedSixTripleTransition_fac K t i hi a.down b.down d.down
      cocycle := fun a b d => completedSixTripleTransition_cocycle K t i hi a.down b.down d.down }
  f_open := fun a b => completedSixF_open K t i hi a.down b.down

abbrev originalSixCompletedGlued : Scheme.{u} := (originalSixCompletedGlueData K t i hi).glued

def originalSixCompletedIncl (a : Option (Fin 5)) : completedSixChart K t i hi a ⟶ originalSixCompletedGlued K t i hi :=
  (originalSixCompletedGlueData K t i hi).ι (ULift.up a)

theorem originalSixCompletedIncl_open (a : Option (Fin 5)) : IsOpenImmersion (originalSixCompletedIncl K t i hi a) :=
  (originalSixCompletedGlueData K t i hi).ι_isOpenImmersion (ULift.up a)

theorem originalSixCompletedCover (x : originalSixCompletedGlued K t i hi) :
    ∃ (a : Option (Fin 5)) (y : completedSixChart K t i hi a), (originalSixCompletedIncl K t i hi a).base y = x := by
  obtain ⟨a, y, h⟩ := (originalSixCompletedGlueData K t i hi).ι_jointly_surjective x
  exact ⟨a.down, y, h⟩

theorem originalSixCompletedPairPullbackInGlued (a b : Option (Fin 5)) :
    IsPullback (completedSixF K t i hi a b) (completedSixT K t i hi a b ≫ completedSixF K t i hi b a)
      (originalSixCompletedIncl K t i hi a) (originalSixCompletedIncl K t i hi b) :=
  ⟨⟨((originalSixCompletedGlueData K t i hi).vPullbackCone (ULift.up a) (ULift.up b)).condition⟩,
    ⟨(originalSixCompletedGlueData K t i hi).vPullbackConeIsLimit (ULift.up a) (ULift.up b)⟩⟩

#print axioms originalSixCompletedGlueData
#print axioms originalSixCompletedIncl_open
#print axioms originalSixCompletedCover
#print axioms originalSixCompletedPairPullbackInGlued

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedGlued
