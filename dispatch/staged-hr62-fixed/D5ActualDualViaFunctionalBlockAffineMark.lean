import D5ActualDualViaFunctionalBlockAffineFrame
import D5ActualDualBlockMarkSplit
import D5ActualDualBundleMarkedChartEnd

/-! The actual affine frame of the constructed dual reads the
same original O inclusion and projection, in their reversed
roles. These are the two precise inputs of the marked End switch. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable (j : Spec A ⟶ X) [IsOpenImmersion j]
variable (pt : NativeActualTPointwiseSplit (nativeActualFunctionalBlockAmbient T) j.opensRange)

theorem nativeActualDualViaFunctionalBlock_affineFrame_unit
    (p : T ⟶ nativeStructureModule X) :
    let W := j.opensRange
    let d := (nativeActualDualViaFunctionalBlock_affineFrame j T pt).val
    ∀ a : chartRing W, d (nativeActualUnitInclusionAtChart W (nativeActualDualBlockUnit p) a) =
      (nativeActualUnitProjectionAtChart W p).dualMap ((dualUnit (S := chartRing W)).symm a) := by
  let W := j.opensRange
  let D := nativeActualDualViaFunctionalBlock_affineFrame j T pt
  let d := D.val
  let I := nativeActualUnitInclusionAtChart W (nativeActualDualBlockUnit p)
  let P := nativeActualUnitProjectionAtChart W p
  have h1 : d (I (1 : chartRing W)) = P := by
    calc
      _ = nativeActualMeetInsideMorphismRead W W le_rfl
          (nativeActualDualSectionMeetHom T W (I 1)) := D.property (I 1)
      _ = nativeActualMeetInsideMorphismRead W W le_rfl (nativeActualMeetCoefficientModuleMap W p) :=
        congrArg (fun q : NativeActualMeetFunctionalHom T W => nativeActualMeetInsideMorphismRead W W le_rfl q)
          (nativeActualDualBlockUnit_one W p)
      _ = _ := nativeActualMeetInsideMorphismRead_global W W le_rfl p
  intro a
  change d (I a) = P.dualMap ((dualUnit (S := chartRing W)).symm a)
  have ha : I a = a • I 1 :=
    (congrArg (fun b : chartRing W => I b) (mul_one a).symm).trans (I.map_smul a 1)
  calc
    _ = d (a • I 1) := congrArg (fun x => d x) ha
    _ = a • P := (d.map_smul a (I 1)).trans (congrArg (fun l => a • l) h1)
    _ = _ := rfl

theorem nativeActualDualViaFunctionalBlock_affineFrame_projection
    (i : nativeStructureModule X ⟶ T) :
    let W := j.opensRange
    let d := (nativeActualDualViaFunctionalBlock_affineFrame j T pt).val
    ∀ x : chartSections W (nativeActualDualViaFunctionalBlock T),
      nativeActualUnitProjectionAtChart W (nativeActualDualBlockProjection i) x =
        (dualUnit (S := chartRing W)) ((nativeActualUnitInclusionAtChart W i).dualMap (d x)) := by
  let W := j.opensRange
  let D := nativeActualDualViaFunctionalBlock_affineFrame j T pt
  intro x
  exact (nativeActualDualBlockProjection_sections W i x).trans
    (congrArg (fun l : NativeActualFunctionalOnOpen T W => l (i.val.app (op W) (1 : chartRing W)))
      (D.property x).symm)

#print axioms nativeActualDualViaFunctionalBlock_affineFrame_unit
#print axioms nativeActualDualViaFunctionalBlock_affineFrame_projection
end HigherReconstruction.D5ActualAffine
end
