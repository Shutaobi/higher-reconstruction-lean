import D5ActualRelativePullbackProjectionAffine
import D5ActualStructurePullbackFaceNatural
import D5ActualPullbackSectionsNaturalTwo

/-! Compatibility of the uniquely pulled original projection on two
actual inverse affine opens. It is checked on generators via the section
unit; no overlap matrix for a different T is introduced. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g T T')

theorem pulledProjectionOnAffine_face
    (U V : X.Opens) (h : V ≤ U) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)
    (baseU : η.IsActualAffineBaseChange U) (baseV : η.IsActualAffineBaseChange V)
    (p : T ⟶ nativeStructureModule X)
    (y : chartSections (g ⁻¹ᵁ U) T') :
    η.pulledProjectionOnAffine V baseV p
        (nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' y) =
      nativeActualOpenRingRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h'
        (η.pulledProjectionOnAffine U baseU p y) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := nativeActualPullbackRing g U
  let E : CommRingCat.{u} := nativeActualPullbackRing g V
  let ρ : D →+* E := nativeActualOpenRingRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h'
  letI : Algebra R D := (g.app U).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ U) T') :=
    Module.compHom (chartSections (g ⁻¹ᵁ U) T') (g.app U).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ U) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Algebra D E := ρ.toAlgebra
  letI : Module D (chartSections (g ⁻¹ᵁ V) T') :=
    nativeActualSectionModule (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T'
  letI : IsScalarTower D E (chartSections (g ⁻¹ᵁ V) T') :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let rest : chartSections (g ⁻¹ᵁ U) T' →ₗ[D] chartSections (g ⁻¹ᵁ V) T' :=
    nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T'
  let pU := η.pulledProjectionOnAffine U baseU p
  let pV := η.pulledProjectionOnAffine V baseV p
  let l : chartSections (g ⁻¹ᵁ U) T' →ₗ[D] E := (pV.restrictScalars D).comp rest
  let r : chartSections (g ⁻¹ᵁ U) T' →ₗ[D] E := (Algebra.linearMap D E).comp pU
  have push : IsBaseChange D (η.sectionAt U) := baseU
  have e : l = r := by
    apply push.algHom_ext l r
    intro x
    have unitNat := nativeActualPullbackSections_square_two_opens g T T' U V h h'
      (η.chartPullback U baseU) (η.chartPullback V baseV) η.nat
      (fun z => (η.chartPullback_reads_unit U baseU z).symm)
      (fun z => (η.chartPullback_reads_unit V baseV z).symm) x
    rw [η.chartPullback_reads_unit, η.chartPullback_reads_unit] at unitNat
    have pNat := PresheafOfModules.naturality_apply p.val (homOfLE h).op x
    change p.val.app (op V) (nativeActualSectionsRestriction U V h T x) =
      nativeActualOpenRingRestriction U V h (p.val.app (op U) x) at pNat
    change pV (rest (η.nat.app (op U) x)) = ρ (pU (η.nat.app (op U) x))
    calc
      _ = pV (η.nat.app (op V) (nativeActualSectionsRestriction U V h T x)) :=
        congrArg pV unitNat.symm
      _ = (g.app V).hom (p.val.app (op V) (nativeActualSectionsRestriction U V h T x)) :=
        η.pulledProjectionOnAffine_reads V baseV p _
      _ = (g.app V).hom (nativeActualOpenRingRestriction U V h (p.val.app (op U) x)) :=
        congrArg (g.app V).hom pNat
      _ = ρ ((g.app U).hom (p.val.app (op U) x)) :=
        nativeActualStructurePullback_face_restriction g U V h h' (p.val.app (op U) x)
      _ = _ := congrArg ρ (η.pulledProjectionOnAffine_reads U baseU p x).symm
  exact LinearMap.congr_fun e y

#print axioms pulledProjectionOnAffine_face
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
