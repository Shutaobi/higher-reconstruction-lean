import D5ActualAtlasEndSeparated
import D5ActualAtlasSectionsRestriction

/-! A coherent family of genuine principal-open End actions on one
existing sheaf glues section values on that affine scheme. The overlap
used below is literally D(a*b), not a chosen common denominator
or an unrelated local section module. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

abbrev nativeSpecBasicOpen (A : CommRingCat.{u}) (a : A) : (Spec A).Opens :=
  PrimeSpectrum.basicOpen a

def nativeSpecBasicBelow (A : CommRingCat.{u}) (U : (Spec A).Opens) :=
  {a : A // nativeSpecBasicOpen A a ≤ U}

theorem nativeSpec_cover_by_basicBelow (A : CommRingCat.{u}) (U : (Spec A).Opens) :
    U ≤ ⨆ a : nativeSpecBasicBelow A U, nativeSpecBasicOpen A a.val := by
  intro x hx
  have basis : TopologicalSpace.Opens.IsBasis (Set.range (nativeSpecBasicOpen A)) :=
    PrimeSpectrum.isBasis_basic_opens (R:=A)
  obtain ⟨_, ⟨V, ⟨a, ha⟩, rfl⟩, hxV, hVU⟩ := basis.exists_subset_of_mem_open hx U.2
  subst V
  exact (le_iSup (fun i : nativeSpecBasicBelow A U => nativeSpecBasicOpen A i.val)
    (⟨a, hVU⟩ : nativeSpecBasicBelow A U)) hxV

structure NativeSpecBasicEndFamily (A : CommRingCat.{u}) (T : (Spec A).Modules) where
  on : ∀ a : A, Module.End (chartRing (nativeSpecBasicOpen A a))
    (chartSections (nativeSpecBasicOpen A a) T)
  natural : ∀ (a b : A) (h : nativeSpecBasicOpen A b ≤ nativeSpecBasicOpen A a)
    (x : chartSections (nativeSpecBasicOpen A a) T),
    nativeActualSectionsRestriction (nativeSpecBasicOpen A a) (nativeSpecBasicOpen A b) h T (on a x) =
      on b (nativeActualSectionsRestriction (nativeSpecBasicOpen A a) (nativeSpecBasicOpen A b) h T x)

namespace NativeSpecBasicEndFamily
variable {A : CommRingCat.{u}} {T : (Spec A).Modules}
variable (e : NativeSpecBasicEndFamily A T) (U : (Spec A).Opens)

def localValue (x : chartSections U T) (i : nativeSpecBasicBelow A U) :
    chartSections (nativeSpecBasicOpen A i.val) T :=
  e.on i.val (nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T x)

theorem localValue_on_basicRefinement (x : chartSections U T)
    (i : nativeSpecBasicBelow A U) (b : A) (h : nativeSpecBasicOpen A b ≤ nativeSpecBasicOpen A i.val) :
    nativeActualSectionsRestriction (nativeSpecBasicOpen A i.val) (nativeSpecBasicOpen A b) h T
        (e.localValue U x i) =
      e.on b (nativeActualSectionsRestriction U (nativeSpecBasicOpen A b) (h.trans i.property) T x) :=
  (e.natural i.val b h _).trans
    (congrArg (e.on b) (nativeActualSectionsRestriction_comp_apply U
      (nativeSpecBasicOpen A i.val) (nativeSpecBasicOpen A b) i.property h T x).symm)

theorem localValue_isCompatible (x : chartSections U T) :
    TopCat.Presheaf.IsCompatible (X:=TopCat.of (Spec A)) T.val.presheaf
      (fun i : nativeSpecBasicBelow A U => nativeSpecBasicOpen A i.val) (e.localValue U x) := by
  intro i j
  let Ui := nativeSpecBasicOpen A i.val
  let Uj := nativeSpecBasicOpen A j.val
  let C := Ui ⊓ Uj
  let D := nativeSpecBasicOpen A (i.val * j.val)
  have same : D = C := PrimeSpectrum.basicOpen_mul i.val j.val
  have hDC : D ≤ C := le_of_eq same
  have hCD : C ≤ D := le_of_eq same.symm
  let xi := nativeActualSectionsRestriction Ui C inf_le_left T (e.localValue U x i)
  let xj := nativeActualSectionsRestriction Uj C inf_le_right T (e.localValue U x j)
  change xi = xj
  have lhs : nativeActualSectionsRestriction C D hDC T xi =
      e.on (i.val * j.val)
        (nativeActualSectionsRestriction U D ((hDC.trans inf_le_left).trans i.property) T x) :=
    (nativeActualSectionsRestriction_comp_apply Ui C D inf_le_left hDC T
      (e.localValue U x i)).symm.trans
    (e.localValue_on_basicRefinement U x i (i.val * j.val) (hDC.trans inf_le_left))
  have rhs : nativeActualSectionsRestriction C D hDC T xj =
      e.on (i.val * j.val)
        (nativeActualSectionsRestriction U D ((hDC.trans inf_le_right).trans j.property) T x) :=
    (nativeActualSectionsRestriction_comp_apply Uj C D inf_le_right hDC T
      (e.localValue U x j)).symm.trans
    (e.localValue_on_basicRefinement U x j (i.val * j.val) (hDC.trans inf_le_right))
  have equal : nativeActualSectionsRestriction C D hDC T xi =
      nativeActualSectionsRestriction C D hDC T xj := lhs.trans rhs.symm
  exact actualSection_eq_of_twoOpenRestrictions D D C hDC hDC (hCD.trans le_sup_left)
    T xi xj equal equal

theorem existsUnique_gluedValue (x : chartSections U T) :
    ∃! y : chartSections U T,
      ∀ i : nativeSpecBasicBelow A U,
        nativeActualSectionsRestriction U (nativeSpecBasicOpen A i.val) i.property T y =
          e.localValue U x i := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (Spec A)) := ⟨T.val.presheaf, T.isSheaf⟩
  exact F.existsUnique_gluing' (fun i : nativeSpecBasicBelow A U => nativeSpecBasicOpen A i.val)
    U (fun i => homOfLE i.property) (nativeSpec_cover_by_basicBelow A U)
    (e.localValue U x) (e.localValue_isCompatible U x)

#print axioms nativeSpec_cover_by_basicBelow
#print axioms localValue_on_basicRefinement
#print axioms localValue_isCompatible
#print axioms existsUnique_gluedValue

end NativeSpecBasicEndFamily
end HigherReconstruction.D5ActualAffine
end
