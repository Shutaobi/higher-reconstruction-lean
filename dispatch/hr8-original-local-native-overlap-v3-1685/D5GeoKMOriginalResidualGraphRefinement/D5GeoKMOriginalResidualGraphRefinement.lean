import D5GeoKMOriginalResidualAmbientRefinement
import D5GeoKMOriginalResidualGraphTriple
import D5GeoKMOriginalResidualGraphOverlapQuotients

/-! Exact restriction from the original graph pair overlap to its
refinement. These are the same true kernel quotients and same ambient
ratio swaps as used in the three-chart cocycle. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal
variable (K : Type u) [Field K] [CharZero K]

theorem localizedGraphGamma_refinement (r : Fin 5) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (localizedGraphGamma K r J').comp (ambientOverlapRefinement K J J' h) =
      localizedGraphGamma K r J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change localizedGraphGamma K r J' (ambientOverlapRefinement K J J' h
      (ambientOpen K J (MvPolynomial.C a))) = localizedGraphGamma K r J (ambientOpen K J (MvPolynomial.C a))
    rw [ambientOverlapRefinement_read, localizedGraphGamma_C, localizedGraphGamma_C]
  · intro j
    change localizedGraphGamma K r J' (ambientOverlapRefinement K J J' h (ratioCoordinate K J j)) =
      localizedGraphGamma K r J (ratioCoordinate K J j)
    rw [ambientOverlapRefinement_ratio, localizedGraphGamma_X, localizedGraphGamma_X]

def actualGraphOverlapRefinement (r : Fin 5) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    CommonGraphOverlap K r J →+* CommonGraphOverlap K r J' :=
  Ideal.Quotient.lift (RingHom.ker (localizedGraphGamma K r J))
    ((commonOverlapMk K r J').comp (ambientOverlapRefinement K J J' h)) (fun a ha => by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change ambientOverlapRefinement K J J' h a ∈ RingHom.ker (localizedGraphGamma K r J')
      apply RingHom.mem_ker.mpr
      have he := DFunLike.congr_fun (localizedGraphGamma_refinement K r J J' h) a
      change localizedGraphGamma K r J' (ambientOverlapRefinement K J J' h a) =
        localizedGraphGamma K r J a at he
      rw [he]
      exact RingHom.mem_ker.mp ha)

theorem actualGraphOverlapRefinement_mk (r : Fin 5) (J J' : Finset (Fin 4)) (h : J ⊆ J')
    (a : AmbientOverlap K J) :
    actualGraphOverlapRefinement K r J J' h (commonOverlapMk K r J a) =
      commonOverlapMk K r J' (ambientOverlapRefinement K J J' h a) := by
  simp only [actualGraphOverlapRefinement, commonOverlapMk, Ideal.Quotient.lift_mk, RingHom.comp_apply]

theorem actualGraphOverlapRefinement_transition (r s : Fin 5) (hrs : r ≤ s)
    (J J' : Finset (Fin 4)) (h : J ⊆ J') (hL : changingSlots r s ⊆ J) :
    (actualGraphOverlapRefinement K s J J' h).comp (commonGraphTransition K r s hrs J hL) =
      (commonGraphTransition K r s hrs J' (fun _ k => h (hL k))).comp
        (actualGraphOverlapRefinement K r J J' h) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change actualGraphOverlapRefinement K s J J' h
    (commonGraphTransition K r s hrs J hL (commonOverlapMk K r J a)) =
      commonGraphTransition K r s hrs J' (fun _ k => h (hL k))
        (actualGraphOverlapRefinement K r J J' h (commonOverlapMk K r J a))
  simp only [actualGraphOverlapRefinement_mk, commonGraphTransition_mk]
  exact congrArg (commonOverlapMk K s J')
    (DFunLike.congr_fun (ambientOverlapRefinement_switch K J J' (changingSlots r s) h hL) a)

theorem originalGraphPair_eq_common_transition (r s : Fin 5) (hrs : r ≤ s) :
    graphOverlapForward K r s hrs =
      commonGraphTransition K r s hrs (changingSlots r s) (fun _ h => h) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  let J := changingSlots r s
  change graphOverlapForward K r s hrs (Ideal.Quotient.mk (leftGraphIdeal K r s) a) =
    commonGraphTransition K r s hrs J (fun _ h => h) (commonOverlapMk K r J a)
  rw [graphOverlapForward_mk, commonGraphTransition_mk, partialAmbientSwitch_whole]

#print axioms localizedGraphGamma_refinement
#print axioms actualGraphOverlapRefinement_mk
#print axioms actualGraphOverlapRefinement_transition
#print axioms originalGraphPair_eq_common_transition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
