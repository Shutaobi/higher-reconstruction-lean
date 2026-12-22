import D5ActualFunctionalFiniteEvalSpecWindow
import D5ActualModuleSectionsGluing

/-! A true pointwise basis of the above affine windows makes the
same finite evaluation an epi of module sheaves. The section lifts
are only on the chosen affine subopens of each test open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules} {n : ℕ}

theorem nativeActualFunctionalFiniteEvaluation_epi_of_specBasis
    (p : Fin n → (T ⟶ nativeStructureModule X))
    (basis : ∀ (V : X.Opens) (x : X), x ∈ V →
      ∃ D : NativeActualFunctionalFiniteEvalSpecWindow p, x ∈ D.opens ∧ D.opens ≤ V) :
    Epi (nativeActualFunctionalFiniteEvaluation p) := by
  classical
  constructor
  intro N g g' he
  apply SheafOfModules.hom_ext
  ext V y
  let W := V.unop
  let I := (↥W)
  let D (i : I) := (basis W i.val i.property).choose
  let U (i : I) := (D i).opens
  have inc (i : I) : U i ≤ W := (basis W i.val i.property).choose_spec.2
  have cover : W ≤ ⨆ i : I, U i := by
    intro x hx
    let i : I := ⟨x, hx⟩
    exact (le_iSup U i) (basis W i.val i.property).choose_spec.1
  refine nativeActualModuleSections_eq_of_restrictions N U W inc cover
    (g.val.app V y) (g'.val.app V y) ?_
  intro i
  let Z := U i
  let k : Z ≤ W := inc i
  let E := nativeActualMeetEndModuleSheaf T
  let a : chartSections Z E := nativeActualSectionsRestriction W Z k E y
  let Φ := nativeActualFunctionalFiniteEvaluation p
  obtain ⟨z, hz⟩ := (D i).sectionSurj a
  have eq : g.val.app (op Z) (Φ.val.app (op Z) z) =
      g'.val.app (op Z) (Φ.val.app (op Z) z) :=
    congrArg (fun f : nativeActualFunctionalFiniteSource T n ⟶ N => f.val.app (op Z) z) he
  calc
    _ = g.val.app (op Z) a :=
      (PresheafOfModules.naturality_apply g.val (homOfLE k).op y).symm
    _ = g.val.app (op Z) (Φ.val.app (op Z) z) :=
      congrArg (fun t : chartSections Z E => g.val.app (op Z) t) hz.symm
    _ = g'.val.app (op Z) (Φ.val.app (op Z) z) := eq
    _ = g'.val.app (op Z) a :=
      congrArg (fun t : chartSections Z E => g'.val.app (op Z) t) hz
    _ = _ := PresheafOfModules.naturality_apply g'.val (homOfLE k).op y

#print axioms nativeActualFunctionalFiniteEvaluation_epi_of_specBasis
end HigherReconstruction.D5ActualAffine
end
