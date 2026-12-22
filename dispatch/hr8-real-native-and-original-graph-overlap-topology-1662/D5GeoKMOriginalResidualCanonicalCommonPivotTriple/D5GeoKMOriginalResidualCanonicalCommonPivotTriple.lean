import D5GeoKMOriginalResidualCanonicalPivotTransition
import D5GeoKMOriginalResidualGraphTriple

/-! The genuine graph cocycle transported to the same three universal
localized pivots, preserving the original old chart. This is the
transition on the common overlap rather than a claim of gluing from
pairwise stated isomorphisms alone. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual
variable (K : Type u) [Field K] [CharZero K]

private def commonGraphOldBase (r : Fin 5) (J : Finset (Fin 4)) :
    OldVChart K →+* CommonGraphOverlap K r J :=
  (commonOverlapMk K r J).comp ((ambientOpen K J).comp MvPolynomial.C)

private theorem commonGraphRead_old (r : Fin 5) (J : Finset (Fin 4)) (a : OldVChart K) :
    actualOverlapQuotReadEquiv K r J (commonGraphOldBase K r J a) =
      universalSwitchedOldBase K r J a := by
  change actualOverlapQuotReadEquiv K r J
    (Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J))
      (ambientOpen K J (MvPolynomial.C a))) =
        openSwitchedPivot K r J (oldToResidual K r a)
  rw [actualOverlapQuotReadEquiv_mk, localizedAmbientPivotRead_on_base, ambientResidualRead_C]

private theorem commonGraphTransition_old (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) (a : OldVChart K) :
    commonGraphTransition K r s hrs J hJ (commonGraphOldBase K r J a) =
      commonGraphOldBase K s J a := by
  change commonGraphTransition K r s hrs J hJ
    (commonOverlapMk K r J (ambientOpen K J (MvPolynomial.C a))) =
      commonOverlapMk K s J (ambientOpen K J (MvPolynomial.C a))
  rw [commonGraphTransition_mk, partialAmbientSwitch_C]

private def commonPivotTransitionRing (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) : SwitchedPivot K r J →+* SwitchedPivot K s J :=
  (actualOverlapQuotReadEquiv K s J).toRingHom.comp
    ((commonGraphTransition K r s hrs J hJ).comp (actualOverlapQuotReadEquiv K r J).symm.toRingHom)

theorem commonPivotTransition_old (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) (a : OldVChart K) :
    commonPivotTransitionRing K r s hrs J hJ (universalSwitchedOldBase K r J a) =
      universalSwitchedOldBase K s J a := by
  change actualOverlapQuotReadEquiv K s J
    (commonGraphTransition K r s hrs J hJ
      ((actualOverlapQuotReadEquiv K r J).symm (universalSwitchedOldBase K r J a))) = _
  rw [← commonGraphRead_old K r J a, RingEquiv.symm_apply_apply, commonGraphTransition_old,
    commonGraphRead_old]

local instance commonPivotOldAlg (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (SwitchedPivot K r J) := (universalSwitchedOldBase K r J).toAlgebra

def commonPivotTransitionAlg (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) : SwitchedPivot K r J →ₐ[OldVChart K] SwitchedPivot K s J where
  toRingHom := commonPivotTransitionRing K r s hrs J hJ
  commutes' a := commonPivotTransition_old K r s hrs J hJ a

theorem firstTwoCommonSlots (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    changingSlots r s ⊆ changingSlots r t := by
  intro j hj
  rw [← changingSlots_append r s t hrs hst]
  exact Finset.mem_union.mpr (Or.inl hj)

theorem lastTwoCommonSlots (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    changingSlots s t ⊆ changingSlots r t := by
  intro j hj
  rw [← changingSlots_append r s t hrs hst]
  exact Finset.mem_union.mpr (Or.inr hj)

theorem commonPivotTransition_cocycle (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    (commonPivotTransitionAlg K s t hst (changingSlots r t) (lastTwoCommonSlots r s t hrs hst)).comp
      (commonPivotTransitionAlg K r s hrs (changingSlots r t) (firstTwoCommonSlots r s t hrs hst)) =
        commonPivotTransitionAlg K r t (hrs.trans hst) (changingSlots r t) (fun _ h => h) := by
  let J := changingSlots r t
  let h₁ := firstTwoCommonSlots r s t hrs hst
  let h₂ := lastTwoCommonSlots r s t hrs hst
  apply AlgHom.ext
  intro a
  let e := actualOverlapQuotReadEquiv K s J
  let x := (actualOverlapQuotReadEquiv K r J).symm a
  change actualOverlapQuotReadEquiv K t J
    (commonGraphTransition K s t hst J h₂ (e.symm (e (commonGraphTransition K r s hrs J h₁ x)))) =
      actualOverlapQuotReadEquiv K t J
        (commonGraphTransition K r t (hrs.trans hst) J (fun _ h => h) x)
  rw [RingEquiv.symm_apply_apply]
  exact congrArg (actualOverlapQuotReadEquiv K t J)
    (DFunLike.congr_fun (original_graph_triple_cocycle K r s t hrs hst) x)

#print axioms commonPivotTransition_old
#print axioms commonPivotTransitionAlg
#print axioms commonPivotTransition_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
