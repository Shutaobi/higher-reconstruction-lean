import D5ActualRelativeSectionUnitFaceReads

/-! The two section lifts agree with actual restrictions when each
reads the same semilinear test unit. Only the first open needs the
affine tensor certificate in this uniqueness argument. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X}
variable {U : X.Modules} {T P : Y.Modules}

theorem affineUnitLifts_readRestriction
    {W V : X.Opens} (h : V ≤ W) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ W)
    (η : NativeActualRelativeSectionUnit g U T) (ξ : NativeActualRelativeSectionUnit g U P)
    (bc : η.IsActualAffineBaseChange W)
    (L : chartSections (g ⁻¹ᵁ W) T →ₗ[chartRing (g ⁻¹ᵁ W)] chartSections (g ⁻¹ᵁ W) P)
    (L' : chartSections (g ⁻¹ᵁ V) T →ₗ[chartRing (g ⁻¹ᵁ V)] chartSections (g ⁻¹ᵁ V) P)
    (reads : ∀ x : chartSections W U, L (η.nat.app (op W) x) = ξ.nat.app (op W) x)
    (reads' : ∀ x : chartSections V U, L' (η.nat.app (op V) x) = ξ.nat.app (op V) x)
    (x : chartSections (g ⁻¹ᵁ W) T) :
    nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' P (L x) =
      L' (nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' T x) := by
  let W' := g ⁻¹ᵁ W
  let V' := g ⁻¹ᵁ V
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := Y.presheaf.obj (op W')
  let E : CommRingCat.{u} := Y.presheaf.obj (op V')
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections W' T) := Module.compHom (chartSections W' T) (g.app W).hom
  letI : IsScalarTower R D (chartSections W' T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let q : D →+* E := (Y.presheaf.map (homOfLE h').op).hom
  letI : Module D (chartSections V' T) := nativeActualSectionModule W' V' h' T
  letI : Module D (chartSections V' P) := nativeActualSectionModule W' V' h' P
  let Ld : chartSections V' T →ₗ[D] chartSections V' P :=
    { toFun := fun z => L' z
      map_add' := fun z z' => map_add L' z z'
      map_smul' := fun u z =>
        (show L' (q u • z) = q u • L' z from map_smul L' (q u) z) }
  have B : IsBaseChange D (η.sectionAt W) := bc
  let rt : chartSections W' T →ₗ[D] chartSections V' T := nativeActualSectionsRestriction W' V' h' T
  let rp : chartSections W' P →ₗ[D] chartSections V' P := nativeActualSectionsRestriction W' V' h' P
  let ru := nativeActualSectionsRestriction W V h U
  let F : chartSections W' T →ₗ[D] chartSections V' P := rp.comp L
  let G : chartSections W' T →ₗ[D] chartSections V' P := Ld.comp rt
  have hF (z : chartSections W' T) : F z = rp (L z) := rfl
  have hG (z : chartSections W' T) : G z = L' (rt z) := rfl
  have agree (y : chartSections W U) : F (η.sectionAt W y) = G (η.sectionAt W y) := by
    rw [η.sectionAt_apply W y, hF, hG]
    calc
      _ = rp (ξ.nat.app (op W) y) := congrArg (fun z : chartSections W' P => rp z) (reads y)
      _ = ξ.nat.app (op V) (ru y) := (ξ.readRestriction h h' y).symm
      _ = L' (η.nat.app (op V) (ru y)) := (reads' (ru y)).symm
      _ = _ := congrArg (fun z : chartSections V' T => L' z) (η.readRestriction h h' y)
  calc
    _ = F x := (hF x).symm
    _ = G x := LinearMap.congr_fun (B.algHom_ext F G agree) x
    _ = _ := hG x

#print axioms affineUnitLifts_readRestriction
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
