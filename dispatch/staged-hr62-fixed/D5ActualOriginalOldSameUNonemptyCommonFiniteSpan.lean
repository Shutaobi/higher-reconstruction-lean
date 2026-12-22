import D5ActualOriginalOldSameUFiniteGlobalGeneratorsOnAffine
import D5ActualSpecOpenPresentationAlongIso
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualOriginalOldSameUFunctionalTransportRead

/-! One finite family of the genuine old global functionals works
on every literal nonempty intersection, including singletons and
pairs. This uses one family for the actual sheaf epi and Čech lifts. The geometric input is the named affine
application of global generation to the same U on each face. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

local instance (W : (independentOldRawScheme K).Opens) : CommRing (chartRing W) :=
  show CommRing ((independentOldRawScheme K).presheaf.obj (op W) : Type u) from inferInstance

abbrev NativeD5OriginalOldSameUNonemptyFaces := {s : Finset (Fin 6) // s.Nonempty}

abbrev nativeD5OriginalOldSameUNonemptyWindow (s : NativeD5OriginalOldSameUNonemptyFaces) : (independentOldRawScheme K).Opens :=
  nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s.val)

def nativeD5OriginalOldSameUNonemptySpecPresentation (s : NativeD5OriginalOldSameUNonemptyFaces) :
    NativeActualSpecOpenPresentation (nativeD5OriginalOldSameUNonemptyWindow K s) := by
  let Q : NativeActualSpecOpenPresentation (nativeD5OriginalCechWindow K ⊤ s.val) := by
    simpa only [nativeD5OriginalCechWindow, top_inf_eq] using
      nativeD5OriginalFiniteFaceSpecPresentation K s.val s.property
  exact (Q.alongIso (nativeToIndependentOldRawIso K)).alongIso
    (nativeD5IndependentOldActualGraphInput K).independentIso

theorem nativeD5OriginalOldSameU_nonemptyCommonFiniteSpan
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (gen : ∀ s : NativeD5OriginalOldSameUNonemptyFaces,
      let W := nativeD5OriginalOldSameUNonemptyWindow K s
      Submodule.span (chartRing W) (Set.range (nativeActualFunctionalAt (T := U) W)) = ⊤) :
    ∃ (r : ℕ) (p : Fin r → (U ⟶ nativeStructureModule (independentOldRawScheme K))),
      ∀ s : NativeD5OriginalOldSameUNonemptyFaces,
        let W := nativeD5OriginalOldSameUNonemptyWindow K s
        Submodule.span (chartRing W) (Set.range (fun i => nativeActualFunctionalAt W (p i))) = ⊤ := by
  classical
  let G := U ⟶ nativeStructureModule (independentOldRawScheme K)
  let w := nativeD5OriginalOldSameUNonemptyWindow K
  have localGen (s : NativeD5OriginalOldSameUNonemptyFaces) :
      ∃ t : Finset G,
        Submodule.span (chartRing (w s))
          (nativeActualFunctionalAt (T := U) (w s) '' (t : Set G)) = ⊤ := by
    exact nativeD5OriginalOldSameU_finiteGlobalGenerators_onAffine K U localRetracts
      (nativeD5OriginalOldSameUNonemptySpecPresentation K s) (gen s)
  choose t ht using localGen
  let A : Finset G := (Finset.univ : Finset (NativeD5OriginalOldSameUNonemptyFaces)).biUnion t
  let e : ↥A ≃ Fin (Fintype.card (↥A)) := Fintype.equivFin (↥A)
  let p (i : Fin (Fintype.card (↥A))) : G := (e.symm i).val
  refine ⟨Fintype.card (↥A), p, ?_⟩
  intro s
  change Submodule.span (chartRing (w s))
    (Set.range (fun i => nativeActualFunctionalAt (w s) (p i))) = ⊤
  have hi : nativeActualFunctionalAt (T := U) (w s) '' (t s : Set G) ⊆
      Set.range (fun i => nativeActualFunctionalAt (w s) (p i)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxA : x ∈ A := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩
    let y : ↥A := ⟨x, hxA⟩
    refine ⟨e y, ?_⟩
    exact congrArg (fun z : ↥A => nativeActualFunctionalAt (w s) z.val) (e.symm_apply_apply y)
  apply top_unique
  calc
    ⊤ = Submodule.span (chartRing (w s))
      (nativeActualFunctionalAt (T := U) (w s) '' (t s : Set G)) := (ht s).symm
    _ ≤ _ := Submodule.span_mono hi

#print axioms nativeD5OriginalOldSameUNonemptySpecPresentation
#print axioms nativeD5OriginalOldSameU_nonemptyCommonFiniteSpan
end HigherReconstruction.D5ActualAffine
end
