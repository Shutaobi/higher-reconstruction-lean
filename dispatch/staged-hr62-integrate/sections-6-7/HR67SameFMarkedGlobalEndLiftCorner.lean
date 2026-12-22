import HR67SameFMarkedCornerMaps
import HR67SameFMarkedGlobalEndPush

/-! Unique original sheaf corner lift along the literal section
evaluation in the already marked coordinates. The sole bijectivity
premise is on that very End map, not any independent algebra isomorphism. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedGlobalEndLiftCorner (i b : Option Unit) :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
    let A := nativeSameFMarkedCornerSummand j p split S i
    let B := nativeSameFMarkedCornerSummand j p split S b
    ∀ (_ : Function.Bijective τ) (q : Module.End R (R × NativeActualGlobalSections S.summand)),
      τ (nativeSameFMarkedCornerVertex j p b) * q * τ (nativeSameFMarkedCornerVertex j p i) = q →
        ∃! g : A.summand ⟶ B.summand, τ (A.cornerReinsert B g) = q := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let ea := nativeSameFMarkedCornerVertex j p i
  let eb := nativeSameFMarkedCornerVertex j p b
  let A : NativeActualMarkedModuleSummand T ea := nativeSameFMarkedCornerSummand j p split S i
  let B : NativeActualMarkedModuleSummand T eb := nativeSameFMarkedCornerSummand j p split S b
  change ∀ (_ : Function.Bijective τ) (q : Module.End R (R × NativeActualGlobalSections S.summand)),
    τ eb * q * τ ea = q → ∃! g : A.summand ⟶ B.summand, τ (A.cornerReinsert B g) = q
  intro ht q hq
  obtain ⟨z, hz⟩ := ht.2 q
  have h : τ (A.cornerReinsert B (A.cornerExtract B z)) = q := calc
    _ = τ (eb * z * ea) := congrArg τ (A.cornerReinsert_extract B z)
    _ = τ eb * τ z * τ ea := by simp only [map_mul]
    _ = q := (congrArg (fun x => τ eb * x * τ ea) hz).trans hq
  refine ⟨A.cornerExtract B z, h, ?_⟩
  intro g hg
  have hz' := ht.1 (hg.trans h.symm)
  calc
    g = A.cornerExtract B (A.cornerReinsert B g) := (A.cornerExtract_reinsert B g).symm
    _ = A.cornerExtract B (A.cornerReinsert B (A.cornerExtract B z)) :=
      congrArg (A.cornerExtract B) hz'
    _ = A.cornerExtract B z := A.cornerExtract_reinsert B (A.cornerExtract B z)

#print axioms nativeSameFMarkedGlobalEndLiftCorner
end HigherReconstruction.D5ActualAffine
end
