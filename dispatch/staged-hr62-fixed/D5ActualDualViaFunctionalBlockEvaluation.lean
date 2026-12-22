import D5ActualDualViaFunctionalBlockAffineFrame

/-! The actual evaluation pairing for the constructed dual and the
same T is natural on genuine restrictions, even before choosing any
affine frame. Its affine read agrees with the exact dual frame. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules)

def nativeActualDualBlockEvaluation (W : X.Opens)
    (z : chartSections W (nativeActualDualViaFunctionalBlock T)) (x : chartSections W T) :
    chartRing W :=
  let B := nativeActualFunctionalBlockAmbient T
  let f := (kernel.ι (nativeActualFunctionalBlockKernelMap T)).val.app (op W) z
  let y := (nativeActualFunctionalBlockBundleInclusion T).val.app (op W) x
  (Limits.prod.fst : B ⟶ nativeStructureModule X).val.app (op W)
    (nativeActualMeetInsideEndRead W W le_rfl B f y)

theorem nativeActualDualBlockEvaluation_restrict {W V : X.Opens} (h : V ≤ W)
    (z : chartSections W (nativeActualDualViaFunctionalBlock T)) (x : chartSections W T) :
    nativeActualDualBlockEvaluation T V
        (nativeActualSectionsRestriction W V h (nativeActualDualViaFunctionalBlock T) z)
        (nativeActualSectionsRestriction W V h T x) =
      (X.presheaf.map (homOfLE h).op).hom (nativeActualDualBlockEvaluation T W z x) := by
  let B := nativeActualFunctionalBlockAmbient T
  let i := nativeActualFunctionalBlockBundleInclusion T
  let q : B ⟶ nativeStructureModule X := Limits.prod.fst
  let p := kernel.ι (nativeActualFunctionalBlockKernelMap T)
  let a := (homOfLE h).op
  let f : End (nativeActualMeetCoefficientSheaf W B) := p.val.app (op W) z
  let y : chartSections W B := i.val.app (op W) x
  have hp : (p.val.app (op V) ((nativeActualDualViaFunctionalBlock T).val.map a z) :
      End (nativeActualMeetCoefficientSheaf V B)) = nativeActualMeetEndRestrict W V h B f :=
    (PresheafOfModules.naturality_apply p.val a z).trans (nativeActualMeetEndModuleSheaf_restrict B h f)
  have hi : i.val.app (op V) (T.val.map a x) = B.val.map a y :=
    PresheafOfModules.naturality_apply i.val a x
  let u := nativeActualMeetInsideEndRead W W le_rfl B f y
  change q.val.app (op V) (nativeActualMeetInsideEndRead V V le_rfl B
    (p.val.app (op V) ((nativeActualDualViaFunctionalBlock T).val.map a z))
      (i.val.app (op V) (T.val.map a x))) =
    (X.presheaf.map a).hom (q.val.app (op W) u)
  rw [hp, hi, nativeActualMeetEndRestrict_insideRead W V V h le_rfl B f]
  calc
    _ = q.val.app (op V) (B.val.map a u) :=
      congrArg (fun t : chartSections V B => q.val.app (op V) t)
        (nativeActualMeetInsideEndRead_natural W W V le_rfl h B f y)
    _ = _ := PresheafOfModules.naturality_apply q.val a u

theorem nativeActualDualBlockEvaluation_affineFrame_read
    {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (pt : NativeActualTPointwiseSplit (nativeActualFunctionalBlockAmbient T) j.opensRange)
    (z : chartSections j.opensRange (nativeActualDualViaFunctionalBlock T))
    (x : chartSections j.opensRange T) :
    (nativeActualDualViaFunctionalBlock_affineFrame j T pt).val z x =
      nativeActualDualBlockEvaluation T j.opensRange z x := by
  let W := j.opensRange
  let d := nativeActualDualViaFunctionalBlock_affineFrame j T pt
  calc
    _ = nativeActualMeetInsideMorphismRead W W le_rfl (nativeActualDualSectionMeetHom T W z) x :=
      congrArg (fun l : NativeActualFunctionalOnOpen T W => l x) (d.property z)
    _ = nativeActualFunctionalLinearOutOfBlock T W
        (nativeActualMeetInsideEndRead W W le_rfl (nativeActualFunctionalBlockAmbient T)
          (nativeActualDualSectionFixedBlock T W z).val) x :=
      congrArg (fun l : NativeActualFunctionalOnOpen T W => l x)
        (nativeActualMeetFunctionalOutOfBlock_insideRead T W (nativeActualDualSectionFixedBlock T W z).val)
    _ = _ := rfl

#print axioms nativeActualDualBlockEvaluation_restrict
#print axioms nativeActualDualBlockEvaluation_affineFrame_read
end HigherReconstruction.D5ActualAffine
end
