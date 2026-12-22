import D5ActualFiniteProjectiveDualFiniteViaCoordinates
import D5ActualOriginalOldSameUWindowFinitePresentation
import D5ActualFunctionalRankOneOnOpen

/-! The same affine old U dual is finite. If the literal reads of all
old global functionals span it, as in the affine application of global
generation, a finite subset of those very functionals suffices. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
variable (localRetracts : ∀ x : independentOldRawScheme K,
  ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
    Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))

local instance (W : (independentOldRawScheme K).Opens) : CommRing (chartRing W) :=
  show CommRing ((independentOldRawScheme K).presheaf.obj (op W) : Type u) from inferInstance

include localRetracts
theorem nativeD5OriginalOldSameU_finiteGlobalGenerators_onAffine
    {W : (independentOldRawScheme K).Opens} (P : NativeActualSpecOpenPresentation W)
    (gen : Submodule.span (chartRing W)
      (Set.range (nativeActualFunctionalAt (T := U) W)) = ⊤) :
    ∃ s : Finset (U ⟶ nativeStructureModule (independentOldRawScheme K)),
      Submodule.span (chartRing W)
        (nativeActualFunctionalAt (T := U) W '' (s : Set _)) = ⊤ := by
  classical
  let R := chartRing W
  let M := chartSections W U
  let D := M →ₗ[R] R
  let G := U ⟶ nativeStructureModule (independentOldRawScheme K)
  let g : G → D := nativeActualFunctionalAt (T := U) W
  have fp := nativeD5OriginalOldSameUWindow_finiteProjective K U localRetracts P
  letI : Module.Finite R M := fp.1
  letI : Module.Projective R M := fp.2
  letI : Module.Finite R D := actualFiniteProjectiveDualFiniteViaCoordinates R M
  have hg : Submodule.span R (Set.range g) = ⊤ := gen
  have fg : (Submodule.span R (Set.range g)).FG := by
    rw [hg]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range g)).mp fg
  have lift (x : ↥s) : ∃ q : G, g q = x.val := hs x.property
  choose q hq using lift
  let t : Finset G := s.attach.image q
  have hi : (s : Set D) ⊆ g '' (t : Set G) := by
    intro x hx
    let a : ↥s := ⟨x, hx⟩
    refine ⟨q a, ?_, hq a⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_attach s a, rfl⟩
  refine ⟨t, top_unique ?_⟩
  calc
    ⊤ = Submodule.span R (s : Set D) := hg.symm.trans heq
    _ ≤ Submodule.span R (g '' (t : Set G)) := Submodule.span_mono hi

#print axioms nativeD5OriginalOldSameU_finiteGlobalGenerators_onAffine
end HigherReconstruction.D5ActualAffine
end
