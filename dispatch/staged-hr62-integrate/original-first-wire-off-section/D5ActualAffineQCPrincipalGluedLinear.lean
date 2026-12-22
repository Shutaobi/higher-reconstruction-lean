import D5ActualAffineQCPrincipalGluedValue

/-! The values glued over the real principal basis give linear,
natural maps on *all* opens below the given affine chart. Restriction
naturality and the top read are tested on actual principal covers. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

private theorem actualSectionRestrict_smul_on_target (T : X.Modules)
    (U V : X.Opens) (h : V ≤ U) (r : chartRing U) (x : chartSections U T) :
    nativeActualSectionsRestriction U V h T (r • x) =
      nativeActualOpenRingRestriction U V h r • nativeActualSectionsRestriction U V h T x := by
  letI : Module (chartRing U) (chartSections V T) := nativeActualSectionModule U V h T
  exact (nativeActualSectionsRestriction U V h T).map_smul r x

variable (j : Spec A ⟶ X) [IsOpenImmersion j]
local notation "U₀" => j.opensRange
local notation "V₀" => nativeActualChartBasicOpen j
local notation "R₀" => X.presheaf.obj (op U₀)
variable (M N : X.Modules) (qc : nativeActualAffineQC X M)
variable (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N)

def nativeActualAffineQC_gluedLinear (W : X.Opens) (hW : W ≤ U₀) :
    chartSections W M →ₗ[chartRing W] chartSections W N := by
  let I := {a : A // V₀ a ≤ W}
  let C (a : I) := V₀ a.val
  have cover : W ≤ ⨆ a : I, C a := nativeActualChart_coverByBasicBelow j W hW
  let y (x : chartSections W M) := nativeActualAffineQC_gluedValue j M N qc f W x hW
  refine { toFun := y, map_add' := ?_, map_smul' := ?_ }
  · intro x x'
    refine nativeActualModuleSections_eq_of_restrictions N C W (fun a => a.property) cover _ _ ?_
    intro a
    change nativeActualSectionsRestriction W (V₀ a.val) a.property N (y (x + x')) =
      nativeActualSectionsRestriction W (V₀ a.val) a.property N (y x + y x')
    simp only [y, map_add, nativeActualAffineQC_gluedValue_reads, nativeActualAffinePrincipalFamilyValue]
  · intro r x
    refine nativeActualModuleSections_eq_of_restrictions N C W (fun a => a.property) cover _ _ ?_
    intro a
    change nativeActualSectionsRestriction W (V₀ a.val) a.property N (y (r • x)) =
      nativeActualSectionsRestriction W (V₀ a.val) a.property N (r • y x)
    simp only [y, actualSectionRestrict_smul_on_target, nativeActualAffineQC_gluedValue_reads,
      nativeActualAffinePrincipalFamilyValue, map_smul]

theorem nativeActualAffineQC_gluedLinear_reads (W : X.Opens) (hW : W ≤ U₀)
    (x : chartSections W M) (a : A) (ha : V₀ a ≤ W) :
    nativeActualSectionsRestriction W (V₀ a) ha N (nativeActualAffineQC_gluedLinear j M N qc f W hW x) =
      nativeActualAffinePrincipalFamilyValue j M N qc f W x a ha :=
  nativeActualAffineQC_gluedValue_reads j M N qc f W x hW a ha

theorem nativeActualAffineQC_gluedLinear_restrict (W Z : X.Opens) (hW : W ≤ U₀) (h : Z ≤ W)
    (x : chartSections W M) :
    nativeActualSectionsRestriction W Z h N (nativeActualAffineQC_gluedLinear j M N qc f W hW x) =
      nativeActualAffineQC_gluedLinear j M N qc f Z (h.trans hW) (nativeActualSectionsRestriction W Z h M x) := by
  let I := {a : A // V₀ a ≤ Z}
  let C (a : I) := V₀ a.val
  have cover : Z ≤ ⨆ a : I, C a := nativeActualChart_coverByBasicBelow j Z (h.trans hW)
  let w := nativeActualAffineQC_gluedLinear j M N qc f W hW x
  refine nativeActualModuleSections_eq_of_restrictions N C Z (fun a => a.property) cover _ _ ?_
  intro a
  let H := a.property.trans h
  calc
    _ = nativeActualSectionsRestriction W (C a) H N w :=
      (nativeActualSectionsRestriction_comp_apply W Z (C a) h a.property N w).symm
    _ = nativeActualAffinePrincipalFamilyValue j M N qc f W x a.val H :=
      nativeActualAffineQC_gluedLinear_reads j M N qc f W hW x a.val H
    _ = nativeActualAffinePrincipalFamilyValue j M N qc f Z
        (nativeActualSectionsRestriction W Z h M x) a.val a.property :=
      congrArg (fun z : chartSections (C a) M => nativeActualAffineQC_principalHom j a.val M N qc f z)
        (nativeActualSectionsRestriction_comp_apply W Z (C a) h a.property M x)
    _ = _ :=
      (nativeActualAffineQC_gluedLinear_reads j M N qc f Z (h.trans hW)
        (nativeActualSectionsRestriction W Z h M x) a.val a.property).symm

theorem nativeActualAffineQC_gluedLinear_top :
    nativeActualAffineQC_gluedLinear j M N qc f U₀ le_rfl = f := by
  apply LinearMap.ext
  intro x
  let I := {a : A // V₀ a ≤ U₀}
  let C (a : I) := V₀ a.val
  have cover : U₀ ≤ ⨆ a : I, C a := nativeActualChart_coverByBasicBelow j U₀ le_rfl
  refine nativeActualModuleSections_eq_of_restrictions N C U₀ (fun a => a.property) cover _ _ ?_
  intro a
  exact (nativeActualAffineQC_gluedLinear_reads j M N qc f U₀ le_rfl x a.val a.property).trans
    (nativeActualAffineQC_principalHom_reads j a.val M N qc f x)

#print axioms nativeActualAffineQC_gluedLinear_restrict
#print axioms nativeActualAffineQC_gluedLinear_top
end HigherReconstruction.D5ActualAffine
end
