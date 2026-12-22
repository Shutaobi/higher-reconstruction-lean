import D5ActualSameOriginalAffinePullbackUniqueness

/-! The unique chart comparison between the two true pullbacks of the
same old sheaf respects the restrictions on the actual inverse opens.
This is the naturality needed for the original marked Čech slots, not
a separate proof on arbitrarily identified local modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}

theorem actualOriginalUnit_restriction_reads {T : Y.Modules}
    (η : NativeActualRelativeSectionUnit g U T) {W V : X.Opens} (h : V ≤ W)
    (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ W) (x : chartSections W U) :
    nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T (η.nat.app (op W) x) =
      η.nat.app (op V) (nativeActualSectionsRestriction W V h U x) := by
  let f : op W ⟶ op V := (homOfLE h).op
  let G := (TopologicalSpace.Opens.map g.base).op
  have hf : G.map f = (homOfLE h').op := Subsingleton.elim _ _
  have n := congrArg
    (fun v : U.val.presheaf.obj (op W) ⟶ (nativeActualSectionsOnPreimages g T).obj (op V) => v x)
    (η.nat.naturality f)
  change η.nat.app (op V) (U.val.presheaf.map f x) =
    T.val.presheaf.map (G.map f) (η.nat.app (op W) x) at n
  rw [hf] at n
  exact n.symm

private theorem actualSectionRestriction_smul_explicit
    {W V : Y.Opens} (h : V ≤ W) (T : Y.Modules)
    (r : chartRing W) (x : chartSections W T) :
    nativeActualSectionsRestriction W V h T (r • x) =
      ((Y.presheaf.map (homOfLE h).op).hom r) • nativeActualSectionsRestriction W V h T x := by
  letI : Module (chartRing W) (chartSections V T) := nativeActualSectionModule W V h T
  exact (nativeActualSectionsRestriction W V h T).map_smul r x

theorem actualSameOriginalAffinePullbackIso_natural
    (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
    {W V : X.Opens} (h : V ≤ W) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ W)
    (hW₁ : η₁.IsActualAffineBaseChange W) (hW₂ : η₂.IsActualAffineBaseChange W)
    (hV₁ : η₁.IsActualAffineBaseChange V) (hV₂ : η₂.IsActualAffineBaseChange V)
    (y : chartSections (g ⁻¹ᵁ W) V₁) :
    actualSameOriginalAffinePullbackIso V η₁ η₂ hV₁ hV₂
      (nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₁ y) =
    nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₂
      (actualSameOriginalAffinePullbackIso W η₁ η₂ hW₁ hW₂ y) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  let E : CommRingCat.{u} := nativeActualPullbackRing g V
  let ρ : D →+* E := (Y.presheaf.map (homOfLE h').op).hom
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) V₁) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) V₁) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) V₁) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let eW := actualSameOriginalAffinePullbackIso W η₁ η₂ hW₁ hW₂
  let eV := actualSameOriginalAffinePullbackIso V η₁ η₂ hV₁ hV₂
  let l₁ := nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₁
  let l₂ := nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₂
  have base : IsBaseChange D (η₁.sectionAt W) := hW₁
  change eV (l₁ y) = l₂ (eW y)
  refine base.inductionOn y (motive := fun z => eV (l₁ z) = l₂ (eW z)) ?_ ?_ ?_ ?_
  · simp only [map_zero]
  · intro x
    change eV (l₁ (η₁.nat.app (op W) x)) = l₂ (eW (η₁.nat.app (op W) x))
    have r₁ := actualOriginalUnit_restriction_reads η₁ h h' x
    have r₂ := actualOriginalUnit_restriction_reads η₂ h h' x
    have e₁ := actualSameOriginalAffinePullbackIso_reads W η₁ η₂ hW₁ hW₂ x
    have e₂ := actualSameOriginalAffinePullbackIso_reads V η₁ η₂ hV₁ hV₂ (nativeActualSectionsRestriction W V h U x)
    exact (congrArg eV r₁).trans (e₂.trans (r₂.symm.trans (congrArg l₂ e₁.symm)))
  · intro r z hz
    change eV (l₁ (r • z)) = l₂ (eW (r • z))
    have h₁ : l₁ (r • z) = ρ r • l₁ z := actualSectionRestriction_smul_explicit h' V₁ r z
    have h₂ : l₂ (r • eW z) = ρ r • l₂ (eW z) := actualSectionRestriction_smul_explicit h' V₂ r (eW z)
    rw [h₁, eV.map_smul, eW.map_smul, h₂, hz]
  · intro a b ha hb
    simp only [map_add, ha, hb]

#print axioms actualOriginalUnit_restriction_reads
#print axioms actualSameOriginalAffinePullbackIso_natural
end HigherReconstruction.D5ActualAffine
end
