import D5ActualAtlasSectionsRestriction
import D5ActualSectionsEndLocalization

/-! Extend a section End map to the actual section module on a principal
open, not one with a separately imposed End restriction. The tensor
comparison is the previously checked one anchored by that same
section restriction. This is the local existence input for descent. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u
variable {X : Scheme.{u}}

theorem nativeActualSectionEnd_existsUnique_on_localizedOpen
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules)
    (S : Submonoid (X.presheaf.obj (op U)))
    (ringLoc :
      letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
        (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (X.presheaf.obj (op W)))
    (moduleLoc : letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W h T
      IsLocalizedModule S
        (show chartSections U T →ₗ[X.presheaf.obj (op U)] chartSections W T from
          nativeActualSectionsRestriction U W h T))
    (f : Module.End (chartRing U) (chartSections U T)) :
    ∃! g : Module.End (chartRing W) (chartSections W T),
      ∀ x : chartSections U T, g (nativeActualSectionsRestriction U W h T x) =
        nativeActualSectionsRestriction U W h T (f x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let B : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R B := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization S B := ringLoc
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R B (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  letI : IsLocalizedModule S r := moduleLoc
  let e : B ⊗[R] chartSections U T ≃ₗ[B] chartSections W T :=
    nativeSectionTensorComparison (D:=B) S r
  let g : Module.End B (chartSections W T) :=
    e.toLinearMap.comp ((f.baseChange B).comp e.symm.toLinearMap)
  have read (x : chartSections U T) : e ((1 : B) ⊗ₜ[R] x) = r x :=
    nativeSectionTensorComparison_one (D:=B) S r x
  have hg (x : chartSections U T) : g (r x) = r (f x) := by
    change e ((f.baseChange B) (e.symm (r x))) = r (f x)
    rw [← read x, e.symm_apply_apply, LinearMap.baseChange_tmul, read]
  refine ⟨g, hg, ?_⟩
  intro k hk
  let kB : Module.End B (chartSections W T) := k
  let kR : Module.End R (chartSections W T) := kB.restrictScalars R
  let gR : Module.End R (chartSections W T) := g.restrictScalars R
  have eR : kR = gR := by
    apply IsLocalizedModule.linearMap_ext (S:=S) (f:=r) r
    apply LinearMap.ext
    intro x
    exact (hk x).trans (hg x).symm
  apply LinearMap.ext
  intro y
  exact LinearMap.congr_fun eR y

#print axioms nativeActualSectionEnd_existsUnique_on_localizedOpen

end HigherReconstruction.D5ActualAffine
end
