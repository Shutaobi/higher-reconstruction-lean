import D5ActualFunctionalRankOneOnOpen
import D5ActualAffineMeetEndReadInjective
import D5ActualMeetInsideEndReadRingHom

/-! On one actual affine window, a finite dual-basis identity for the
restricted global functionals gives a literal lift of each genuine
same-T endomorphism. The lift applies that endomorphism to the basis
vectors; no equality of unrelated endomorphism algebras is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators

universe u
variable {X : Scheme.{u}} {T : X.Modules}

private theorem sectionRestrictSelf (W : X.Opens) (x : chartSections W T) :
    nativeActualSectionsRestriction W W le_rfl T x = x := by
  let f : op W ⟶ op W := (homOfLE (le_rfl : W ≤ W)).op
  change T.val.presheaf.map f x = x
  have hf : f = 𝟙 (op W) := Subsingleton.elim _ _
  calc
    _ = T.val.presheaf.map (𝟙 (op W)) x :=
      congrArg (fun g : op W ⟶ op W => T.val.presheaf.map g x) hf
    _ = (𝟙 (T.val.presheaf.obj (op W))) x :=
      congrArg (fun g : T.val.presheaf.obj (op W) ⟶ T.val.presheaf.obj (op W) => g x)
        (T.val.presheaf.map_id (op W))
    _ = x := rfl

theorem nativeActualMeetFunctionalRankOne_finiteSurj_onSpec
    {A : CommRingCat.{u}} {j : Spec A ⟶ X} [IsOpenImmersion j]
    (L : NativeOriginalChartSectionLocalizations j T)
    {n : ℕ} (p : Fin n → (T ⟶ nativeStructureModule X))
    (b : Fin n → chartSections j.opensRange T)
    (hb : ∀ x : chartSections j.opensRange T,
      (∑ i, nativeActualFunctionalAt j.opensRange (p i) x • b i) = x) :
    Function.Surjective
      (fun m : Fin n → chartSections j.opensRange T =>
        ∑ i, nativeActualMeetFunctionalRankOne j.opensRange (p i) (m i)) := by
  intro g
  let W := j.opensRange
  let read := nativeActualMeetInsideEndReadRingHom W W le_rfl T
  let e : Module.End (chartRing W) (chartSections W T) := read g
  let a (i : Fin n) := nativeActualMeetFunctionalRankOne W (p i) (e (b i))
  refine ⟨fun i => e (b i), ?_⟩
  apply nativeActualMeetEndRead_injective_of_chartLocalizations L
  apply LinearMap.ext
  intro x
  change read (∑ i, a i) x = e x
  have ha (i : Fin n) : read (a i) = nativeActualFunctionalRankOneAt W (p i) (e (b i)) := by
    change nativeActualMeetInsideEndRead W W le_rfl T (a i) = _
    exact (nativeActualMeetFunctionalRankOne_insideRead W W le_rfl (p i) (e (b i))).trans
      (congrArg (nativeActualFunctionalRankOneAt W (p i)) (sectionRestrictSelf W (e (b i))))
  calc
    _ = ∑ i, read (a i) x := by rw [map_sum, LinearMap.sum_apply]
    _ = ∑ i, nativeActualFunctionalAt W (p i) x • e (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact LinearMap.congr_fun (ha i) x
    _ = e (∑ i, nativeActualFunctionalAt W (p i) x • b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (map_smul e (nativeActualFunctionalAt W (p i) x) (b i)).symm
    _ = _ := congrArg (fun z : chartSections W T => e z) (hb x)

#print axioms nativeActualMeetFunctionalRankOne_finiteSurj_onSpec
end HigherReconstruction.D5ActualAffine
end
