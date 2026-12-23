import HigherReconstruction.D5GeoCompletedChartTarget
import HigherReconstruction.PaperJoins.Sec081D5OriginalStructuralSheafSelectedRead

/-! The *original universal* structural equation, before any disk or completion,
supplies the disk coordinate identities on the same sheaf endomorphism ring.
The ambient action below is precisely the one used by the Čech augmentation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open AlgebraicGeometry CategoryTheory Opposite GenericDoubleRoot Singular
universe u
set_option autoImplicit false
variable {K : Type u} [Field K] {X : Scheme.{u}}

private abbrev tautTopPull22 (p : X ⟶ Spec (CommRingCat.of (Ambient K))) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Ambient K))).inv ≫ p.appTop).hom

/-- If the relative family is already given over its displayed hypersurface,
the original structural equation holds scheme-theoretically, including nilpotents. -/
theorem originalTautUniversalRelationOfTarget22
    (q : X ⟶ Spec (CommRingCat.of (Total K))) :
    tautTopPull22 (q ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (universalIdeal K))))
      (universalH K) = 0 := by
  let m : CommRingCat.of (Ambient K) ⟶ CommRingCat.of (Total K) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (universalIdeal K))
  have e := CategoryTheory.congr_fun (Scheme.ΓSpecIso_inv_naturality m) (universalH K)
  change (Scheme.ΓSpecIso (CommRingCat.of (Total K))).inv.hom (m.hom (universalH K)) =
    (Spec.map m).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Ambient K))).inv.hom (universalH K)) at e
  have hm : m.hom (universalH K) = 0 := universal_zero K
  change q.appTop.hom ((Spec.map m).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Ambient K))).inv.hom (universalH K))) = 0
  rw [← e, hm, map_zero, map_zero]

variable (p : X ⟶ Spec (CommRingCat.of (Ambient K))) (U : X.Modules)
variable (eqn : tautTopPull22 p (universalH K) = 0)

include eqn in
private theorem tautLocalKills22 (W : X.Opensᵒᵖ) :
    letI := originalGeometricLocalEndAmbient22 p U W
    algebraMap (Ambient K) (CategoryTheory.End (U.val.obj W)) (universalH K) = 0 := by
  let N : ModuleCat (X.presheaf.obj W) := U.val.obj W
  let r : op (⊤ : X.Opens) ⟶ W := (homOfLE (le_top : W.unop ≤ (⊤ : X.Opens))).op
  change algebraMap (X.presheaf.obj W) (CategoryTheory.End N)
    ((X.presheaf.map r).hom (tautTopPull22 p (universalH K))) = 0
  rw [eqn, map_zero, map_zero]

include eqn in
/-- The defining relation annihilates the *same* global endomorphisms whose
restrictions give originalPhysicalSurfaceAugment22. No matrix evaluation,
change of frame, or independently selected Surface action is supplied. -/
theorem originalTautStructuralEndOnFamily22 :
    letI := originalGeometricEndAmbient22 p U
    OnFamily (K:=K) (CategoryTheory.End U) := by
  letI := originalGeometricEndAmbient22 p U
  have hz : algebraMap (Ambient K) (CategoryTheory.End U) (universalH K) = 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.Hom.ext
    exact funext (fun W => congrArg (fun e : CategoryTheory.End (U.val.obj W) => e.asHom)
      (tautLocalKills22 p U eqn W))
  intro n
  rw [Algebra.smul_def, hz, zero_mul]

variable [CharZero K] [Algebra (Cartan K) (Base K)]
variable (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)

/-- All three X/Y/Z tensor equations for the structural map on the
original endomorphism ring; use the actual e0/e2 projectors as n. -/
theorem originalTautStructuralEndDiskCoordinates22 :
    let E := CategoryTheory.End U
    letI : Algebra (Ambient K) E := originalGeometricEndAmbient22 p U
    letI : Algebra (Cartan K) E := Algebra.compHom E (algebraMap (Cartan K) (Ambient K))
    letI : IsScalarTower (Cartan K) (Ambient K) E :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := familyAlgebra c mark (originalTautStructuralEndOnFamily22 p U eqn)
    OnCoordinates c E := by
  let E := CategoryTheory.End U
  letI : Algebra (Ambient K) E := originalGeometricEndAmbient22 p U
  letI : Algebra (Cartan K) E := Algebra.compHom E (algebraMap (Cartan K) (Ambient K))
  letI : IsScalarTower (Cartan K) (Ambient K) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact familyCoordinates c mark (originalTautStructuralEndOnFamily22 p U eqn)

/-- Directly from the original map to the total hypersurface, with no
equation or coordinate equality supplied in addition to that map. -/
theorem originalTautTotalTargetDiskCoordinates22
    (q : X ⟶ Spec (CommRingCat.of (Total K))) :
    let p₀ := q ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (universalIdeal K)))
    let E := CategoryTheory.End U
    letI : Algebra (Ambient K) E := originalGeometricEndAmbient22 p₀ U
    letI : Algebra (Cartan K) E := Algebra.compHom E (algebraMap (Cartan K) (Ambient K))
    letI : IsScalarTower (Cartan K) (Ambient K) E :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := familyAlgebra c mark
      (originalTautStructuralEndOnFamily22 p₀ U (originalTautUniversalRelationOfTarget22 q))
    OnCoordinates c E :=
  originalTautStructuralEndDiskCoordinates22
    (q ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (universalIdeal K)))) U
    (originalTautUniversalRelationOfTarget22 q) c mark

#print axioms originalTautTotalTargetDiskCoordinates22
#print axioms originalTautUniversalRelationOfTarget22
#print axioms originalTautStructuralEndOnFamily22
#print axioms originalTautStructuralEndDiskCoordinates22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end