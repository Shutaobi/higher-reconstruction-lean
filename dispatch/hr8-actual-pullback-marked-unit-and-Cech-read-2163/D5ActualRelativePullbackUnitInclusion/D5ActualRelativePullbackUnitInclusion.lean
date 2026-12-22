import D5ActualRelativeSectionUnit
import D5ActualUnitInclusionFromGlobalSection

/-! Pull back the actual original inclusion O → T by its global unit
section, through the genuine natural section unit of the same pullback.
The target inclusion is not an independently chosen structure summand. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g T T')

def pulledUnitSection (j : nativeStructureModule X ⟶ T) :
    chartSections (⊤ : Y.Opens) T' :=
  η.nat.app (op (⊤ : X.Opens)) (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))

def pulledUnitInclusion (j : nativeStructureModule X ⟶ T) :
    nativeStructureModule Y ⟶ T' :=
  nativeActualUnitInclusionOfSection T' (η.pulledUnitSection j)

theorem pulledUnitInclusion_reads_one (j : nativeStructureModule X ⟶ T) (W : X.Opens) :
    (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) (1 : chartRing (g ⁻¹ᵁ W)) =
      η.nat.app (op W) (j.val.app (op W) (1 : chartRing W)) := by
  change (nativeActualUnitInclusionOfSection T' (η.pulledUnitSection j)).val.app
    (op (g ⁻¹ᵁ W)) (1 : chartRing (g ⁻¹ᵁ W)) = _
  rw [nativeActualUnitInclusionOfSection_reads]
  let j₁ : chartSections (⊤ : X.Opens) T :=
    j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  let f : op (⊤ : X.Opens) ⟶ op W := (homOfLE le_top).op
  let q : op (⊤ : Y.Opens) ⟶ op (g ⁻¹ᵁ W) := (homOfLE le_top).op
  let G := (TopologicalSpace.Opens.map g.base).op
  have hface : G.map f = q := Subsingleton.elim _ _
  have hn := congrArg
    (fun k : T.val.presheaf.obj (op (⊤ : X.Opens)) ⟶ (nativeActualSectionsOnPreimages g T').obj (op W) => k j₁)
    (η.nat.naturality f)
  change η.nat.app (op W) (T.val.presheaf.map f j₁) =
    T'.val.presheaf.map (G.map f) (η.nat.app (op (⊤ : X.Opens)) j₁) at hn
  rw [hface] at hn
  change η.nat.app (op W) (nativeActualSectionsRestriction ⊤ W le_top T
    (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))) =
    nativeActualSectionsRestriction (⊤ : Y.Opens) (g ⁻¹ᵁ W) le_top T' (η.pulledUnitSection j) at hn
  rw [originalUnitInclusion_restrict] at hn
  exact hn.symm

theorem pulledUnitInclusion_reads
    (j : nativeStructureModule X ⟶ T) (W : X.Opens) (r : chartRing W) :
    (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) =
      η.nat.app (op W) (j.val.app (op W) r) := by
  let V := g ⁻¹ᵁ W
  let a : chartRing V := (g.app W).hom r
  let act : chartRing V → chartSections V T' → chartSections V T' := fun b z => b • z
  have old := (j.val.app (op W)).hom.map_smul r (1 : chartRing W)
  change j.val.app (op W) (r * 1) = r • (j.val.app (op W) (1 : chartRing W) : chartSections W T) at old
  rw [mul_one] at old
  have new := ((η.pulledUnitInclusion j).val.app (op V)).hom.map_smul a (1 : chartRing V)
  change (η.pulledUnitInclusion j).val.app (op V) (a * 1) =
    act a ((η.pulledUnitInclusion j).val.app (op V) (1 : chartRing V)) at new
  rw [mul_one] at new
  calc
    _ = act a ((η.pulledUnitInclusion j).val.app (op V) (1 : chartRing V)) := new
    _ = act a (η.nat.app (op W) (j.val.app (op W) (1 : chartRing W))) :=
      congrArg (act a) (η.pulledUnitInclusion_reads_one j W)
    _ = η.nat.app (op W) (r • (j.val.app (op W) (1 : chartRing W) : chartSections W T)) :=
      (η.smul_app W r (j.val.app (op W) (1 : chartRing W))).symm
    _ = _ := congrArg (fun z : chartSections W T => η.nat.app (op W) z) old.symm

theorem pulledUnitInclusion_retract
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (p' : T' ⟶ nativeStructureModule Y) (split : j ≫ p = 𝟙 (nativeStructureModule X))
    (readP : ∀ x : chartSections (⊤ : X.Opens) T,
      p'.val.app (op (⊤ : Y.Opens)) (η.nat.app (op (⊤ : X.Opens)) x) =
        g.appTop.hom (p.val.app (op (⊤ : X.Opens)) x)) :
    η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule Y) := by
  apply nativeActualUnitInclusionOfSection_retract T' (η.pulledUnitSection j) p'
  have h := congrArg (fun f : nativeStructureModule X ⟶ nativeStructureModule X =>
    f.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) split
  change p.val.app (op (⊤ : X.Opens)) (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) =
    (1 : chartRing (⊤ : X.Opens)) at h
  change p'.val.app (op (⊤ : Y.Opens))
    (η.nat.app (op (⊤ : X.Opens)) (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))) = _
  rw [readP, h, map_one]

#print axioms pulledUnitSection
#print axioms pulledUnitInclusion_reads_one
#print axioms pulledUnitInclusion_reads
#print axioms pulledUnitInclusion_retract
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
