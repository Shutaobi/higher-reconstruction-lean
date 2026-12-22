import D5ActualAtlasSelectedDualFrameTensor
import D5ActualMarkedUnitSplitSheafReadback

/-! Carry the marked O (unit, paired dual functional, projector) in
the finite-projective case using the same original sheaf arrows,
rather than freeness or a new split at the target. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [Fintype I]
variable {T : X.Modules} {U W : X.Opens}

structure NativeActualSectionDualFrameMarked (U : X.Opens) (F : NativeActualSectionDualFrame I T U)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (i₀ : I) : Prop where
  unit : F.vector i₀ = j.val.app (op U) (1 : chartRing U)
  projection : ∀ x : chartSections U T, F.coefficient i₀ x = p.val.app (op U) x

theorem nativeActualDualFrameMarked_targetRead
    (h : W ≤ U) (F : NativeActualSectionDualFrame I T U) (G : NativeActualDualFrameFaceReads h F)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (i₀ : I)
    (mark : NativeActualSectionDualFrameMarked U F j p i₀)
    (S : Submonoid (chartRing U))
    (ringLoc :
      letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) :
    nativeActualSectionsRestriction U W h T (F.vector i₀) = j.val.app (op W) (1 : chartRing W) ∧
    (∀ y : chartSections W T, G.targetCoeff i₀ y = p.val.app (op W) y) := by
  constructor
  · rw [mark.unit]
    exact originalUnitInclusion_restrict j U W h
  · let R : CommRingCat.{u} := X.presheaf.obj (op U)
    let D : CommRingCat.{u} := X.presheaf.obj (op W)
    letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
    letI : IsScalarTower R D (chartSections W T) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
    letI : IsLocalizedModule S r := nativeActualDualFrameFace_localizes h F G S ringLoc
    let q : chartSections W T →ₗ[D] D := (p.val.app (op W)).hom
    let qR : chartSections W T →ₗ[R] D := q.restrictScalars R
    let gR : chartSections W T →ₗ[R] D := (G.targetCoeff i₀).restrictScalars R
    have same : gR = qR := by
      apply IsLocalizedModule.linearMap_ext (S:=S) (f:=r) r
      apply LinearMap.ext
      intro x
      change G.targetCoeff i₀ (r x) = p.val.app (op W) (r x)
      calc
        _ = (X.presheaf.map (homOfLE h).op).hom (F.coefficient i₀ x) := G.coeff_reads i₀ x
        _ = (X.presheaf.map (homOfLE h).op).hom (p.val.app (op U) x) :=
          congrArg (fun b : R => (X.presheaf.map (homOfLE h).op).hom b) (mark.projection x)
        _ = _ := (PresheafOfModules.naturality_apply p.val (homOfLE h).op x).symm
    exact fun y => LinearMap.congr_fun same y

theorem nativeActualDualFrameMarked_projectorRead
    (h : W ≤ U) (F : NativeActualSectionDualFrame I T U) (G : NativeActualDualFrameFaceReads h F)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (original : p ≫ j = e₀) (i₀ : I) (mark : NativeActualSectionDualFrameMarked U F j p i₀)
    (S : Submonoid (chartRing U))
    (ringLoc :
      letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) (x : chartSections W T) :
    evalLinear W T e₀ x =
      G.targetCoeff i₀ x • nativeActualSectionsRestriction U W h T (F.vector i₀) := by
  have base := congrArg (fun f : T ⟶ T => evalLinear W T f x) original
  change j.val.app (op W) (p.val.app (op W) x) = evalLinear W T e₀ x at base
  have reads := nativeActualDualFrameMarked_targetRead h F G j p i₀ mark S ringLoc
  have scalar := (j.val.app (op W)).hom.map_smul (G.targetCoeff i₀ x) (1 : chartRing W)
  change j.val.app (op W) (G.targetCoeff i₀ x * 1) =
    G.targetCoeff i₀ x • j.val.app (op W) (1 : chartRing W) at scalar
  rw [← base, ← reads.2 x, reads.1]
  simpa only [mul_one] using scalar

#print axioms nativeActualDualFrameMarked_targetRead
#print axioms nativeActualDualFrameMarked_projectorRead
end HigherReconstruction.D5ActualAffine
end
