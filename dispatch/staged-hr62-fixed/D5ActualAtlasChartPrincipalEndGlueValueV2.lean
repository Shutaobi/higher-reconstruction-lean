import D5ActualAtlasChartPrincipalEndFamily
import D5ActualAtlasEndSeparated

/-! Compatible principal End actions glue on any smaller original
open W of the chart, using sections of the same T on X. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeOriginalChartBasicEndFamily
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {j : Spec A ⟶ X}
  [IsOpenImmersion j] {T : X.Modules}
variable (e : NativeOriginalChartBasicEndFamily j T) (W : X.Opens)

def localValue (x : chartSections W T) (i : nativeActualChartBasicBelow j W) :
    chartSections (nativeActualChartBasicOpen j i.val) T :=
  e.on i.val (nativeActualSectionsRestriction W (nativeActualChartBasicOpen j i.val) i.property T x)

theorem localValue_on_refinement (x : chartSections W T) (i : nativeActualChartBasicBelow j W)
    (b : A) (h : nativeActualChartBasicOpen j b ≤ nativeActualChartBasicOpen j i.val) :
    nativeActualSectionsRestriction (nativeActualChartBasicOpen j i.val) (nativeActualChartBasicOpen j b) h T
        (e.localValue W x i) =
      e.on b (nativeActualSectionsRestriction W (nativeActualChartBasicOpen j b) (h.trans i.property) T x) :=
  (e.natural i.val b h _).trans
    (congrArg (e.on b) (nativeActualSectionsRestriction_comp_apply W
      (nativeActualChartBasicOpen j i.val) (nativeActualChartBasicOpen j b) i.property h T x).symm)

theorem localValue_compatible (x : chartSections W T) :
    TopCat.Presheaf.IsCompatible (X:=TopCat.of X) T.val.presheaf
      (fun i : nativeActualChartBasicBelow j W => nativeActualChartBasicOpen j i.val) (e.localValue W x) := by
  intro i k
  let Wi := nativeActualChartBasicOpen j i.val
  let Wk := nativeActualChartBasicOpen j k.val
  let C := Wi ⊓ Wk
  let D := nativeActualChartBasicOpen j (i.val * k.val)
  have same : D = C := nativeActualChartBasicOpen_mul j i.val k.val
  have hDC : D ≤ C := le_of_eq same
  have hCD : C ≤ D := le_of_eq same.symm
  let xi := nativeActualSectionsRestriction Wi C inf_le_left T (e.localValue W x i)
  let xk := nativeActualSectionsRestriction Wk C inf_le_right T (e.localValue W x k)
  change xi = xk
  have l : nativeActualSectionsRestriction C D hDC T xi =
      e.on (i.val * k.val)
        (nativeActualSectionsRestriction W D ((hDC.trans inf_le_left).trans i.property) T x) :=
    (nativeActualSectionsRestriction_comp_apply Wi C D inf_le_left hDC T
      (e.localValue W x i)).symm.trans
      (e.localValue_on_refinement W x i (i.val * k.val) (hDC.trans inf_le_left))
  have r : nativeActualSectionsRestriction C D hDC T xk =
      e.on (i.val * k.val)
        (nativeActualSectionsRestriction W D ((hDC.trans inf_le_right).trans k.property) T x) :=
    (nativeActualSectionsRestriction_comp_apply Wk C D inf_le_right hDC T
      (e.localValue W x k)).symm.trans
      (e.localValue_on_refinement W x k (i.val * k.val) (hDC.trans inf_le_right))
  have eq : nativeActualSectionsRestriction C D hDC T xi = nativeActualSectionsRestriction C D hDC T xk :=
    l.trans r.symm
  exact actualSection_eq_of_twoOpenRestrictions D D C hDC hDC (hCD.trans le_sup_left) T xi xk eq eq

variable (hW : W ≤ j.opensRange)

include hW in
theorem existsUnique_gluedValue (x : chartSections W T) :
    ∃! z : chartSections W T, ∀ i : nativeActualChartBasicBelow j W,
      nativeActualSectionsRestriction W (nativeActualChartBasicOpen j i.val) i.property T z =
        e.localValue W x i := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  exact F.existsUnique_gluing' (fun i : nativeActualChartBasicBelow j W => nativeActualChartBasicOpen j i.val)
    W (fun i => homOfLE i.property) (nativeActualChart_coverByBasicBelow j W hW)
    (e.localValue W x) (e.localValue_compatible W x)

def gluedValue (x : chartSections W T) : chartSections W T :=
  (e.existsUnique_gluedValue W hW x).exists.choose

theorem gluedValue_reads (x : chartSections W T) (i : nativeActualChartBasicBelow j W) :
    nativeActualSectionsRestriction W (nativeActualChartBasicOpen j i.val) i.property T (e.gluedValue W hW x) =
      e.localValue W x i :=
  (e.existsUnique_gluedValue W hW x).exists.choose_spec i

#print axioms localValue_on_refinement
#print axioms localValue_compatible
#print axioms existsUnique_gluedValue
#print axioms gluedValue_reads
end HigherReconstruction.D5ActualAffine.NativeOriginalChartBasicEndFamily
end
