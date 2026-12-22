import D5ActualAffineQCPrincipalHomNaturality
import D5ActualModuleSectionsGluing
import D5ActualAtlasChartPrincipalBasis

/-! Glue the literal principal extensions on every open below the
same affine chart. Compatibility on a pair is witnessed on its
actual family of contained principal opens, so no principal-pair
identification or replacement affine model is required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j]
local notation "U₀" => j.opensRange
local notation "V₀" => nativeActualChartBasicOpen j
local notation "R₀" => X.presheaf.obj (op U₀)
variable (M N : X.Modules) (qc : nativeActualAffineQC X M)
variable (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N)
variable (W : X.Opens) (x : chartSections W M)

abbrev nativeActualAffinePrincipalFamilyValue (a : A) (ha : V₀ a ≤ W) : chartSections (V₀ a) N :=
  nativeActualAffineQC_principalHom j a M N qc f (nativeActualSectionsRestriction W (V₀ a) ha M x)

theorem nativeActualAffinePrincipalFamilyValue_restrict (a b : A) (ha : V₀ a ≤ W)
    (hba : V₀ b ≤ V₀ a) :
    nativeActualSectionsRestriction (V₀ a) (V₀ b) hba N
        (nativeActualAffinePrincipalFamilyValue j M N qc f W x a ha) =
      nativeActualAffinePrincipalFamilyValue j M N qc f W x b (hba.trans ha) := by
  calc
    _ = nativeActualAffineQC_principalHom j b M N qc f
        (nativeActualSectionsRestriction (V₀ a) (V₀ b) hba M (nativeActualSectionsRestriction W (V₀ a) ha M x)) :=
      nativeActualAffineQC_principalHom_natural j a b M N qc f hba
        (nativeActualSectionsRestriction W (V₀ a) ha M x)
    _ = _ :=
      congrArg (fun z : chartSections (V₀ b) M => nativeActualAffineQC_principalHom j b M N qc f z)
        (nativeActualSectionsRestriction_comp_apply W (V₀ a) (V₀ b) ha hba M x).symm

theorem nativeActualAffinePrincipalFamilyValue_compatible (a b : A)
    (ha : V₀ a ≤ W) (hb : V₀ b ≤ W) :
    nativeActualSectionsRestriction (V₀ a) (V₀ a ⊓ V₀ b) inf_le_left N
        (nativeActualAffinePrincipalFamilyValue j M N qc f W x a ha) =
      nativeActualSectionsRestriction (V₀ b) (V₀ a ⊓ V₀ b) inf_le_right N
        (nativeActualAffinePrincipalFamilyValue j M N qc f W x b hb) := by
  let Q := V₀ a ⊓ V₀ b
  have hQU : Q ≤ U₀ := le_trans inf_le_left (nativeActualChartBasicOpen_le j a)
  let I := {c : A // V₀ c ≤ Q}
  let C (c : I) := V₀ c.val
  have cover : Q ≤ ⨆ c : I, C c := nativeActualChart_coverByBasicBelow j Q hQU
  refine nativeActualModuleSections_eq_of_restrictions N C Q (fun c => c.property) cover _ _ ?_
  intro c
  let hca : C c ≤ V₀ a := c.property.trans inf_le_left
  let hcb : C c ≤ V₀ b := c.property.trans inf_le_right
  let va := nativeActualAffinePrincipalFamilyValue j M N qc f W x a ha
  let vb := nativeActualAffinePrincipalFamilyValue j M N qc f W x b hb
  change nativeActualSectionsRestriction Q (C c) c.property N
      (nativeActualSectionsRestriction (V₀ a) Q inf_le_left N va) =
    nativeActualSectionsRestriction Q (C c) c.property N
      (nativeActualSectionsRestriction (V₀ b) Q inf_le_right N vb)
  calc
    _ = nativeActualSectionsRestriction (V₀ a) (C c) hca N va :=
      (nativeActualSectionsRestriction_comp_apply (V₀ a) Q (C c) inf_le_left c.property N va).symm
    _ = nativeActualAffinePrincipalFamilyValue j M N qc f W x c.val (hca.trans ha) :=
      nativeActualAffinePrincipalFamilyValue_restrict j M N qc f W x a c.val ha hca
    _ = nativeActualSectionsRestriction (V₀ b) (C c) hcb N vb :=
      (nativeActualAffinePrincipalFamilyValue_restrict j M N qc f W x b c.val hb hcb).symm
    _ = _ :=
      nativeActualSectionsRestriction_comp_apply (V₀ b) Q (C c) inf_le_right c.property N vb

theorem nativeActualAffineQC_gluePrincipal_existsUnique (hW : W ≤ U₀) :
    ∃! y : chartSections W N, ∀ a : {a : A // V₀ a ≤ W},
      nativeActualSectionsRestriction W (V₀ a.val) a.property N y =
        nativeActualAffinePrincipalFamilyValue j M N qc f W x a.val a.property := by
  let I := {a : A // V₀ a ≤ W}
  let C (a : I) := V₀ a.val
  have cover : W ≤ ⨆ a : I, C a := nativeActualChart_coverByBasicBelow j W hW
  exact nativeActualModuleSections_glue_unique N C W (fun a => a.property) cover
    (fun a => nativeActualAffinePrincipalFamilyValue j M N qc f W x a.val a.property)
    (fun a b => nativeActualAffinePrincipalFamilyValue_compatible j M N qc f W x a.val b.val a.property b.property)

def nativeActualAffineQC_gluedValue (hW : W ≤ U₀) : chartSections W N :=
  Classical.choose (nativeActualAffineQC_gluePrincipal_existsUnique j M N qc f W x hW).exists

theorem nativeActualAffineQC_gluedValue_reads (hW : W ≤ U₀) (a : A) (ha : V₀ a ≤ W) :
    nativeActualSectionsRestriction W (V₀ a) ha N (nativeActualAffineQC_gluedValue j M N qc f W x hW) =
      nativeActualAffinePrincipalFamilyValue j M N qc f W x a ha :=
  (Classical.choose_spec (nativeActualAffineQC_gluePrincipal_existsUnique j M N qc f W x hW).exists) ⟨a, ha⟩

#print axioms nativeActualAffinePrincipalFamilyValue_compatible
#print axioms nativeActualAffineQC_gluePrincipal_existsUnique
#print axioms nativeActualAffineQC_gluedValue_reads
end HigherReconstruction.D5ActualAffine
end
