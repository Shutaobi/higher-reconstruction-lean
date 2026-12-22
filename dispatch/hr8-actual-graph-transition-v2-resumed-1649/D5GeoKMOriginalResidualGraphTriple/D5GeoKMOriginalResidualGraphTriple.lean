import D5GeoKMOriginalResidualGraphTransition
import D5GeoKMOriginalResidualAmbientTriple

/-! The genuine graph-ideal quotient obeys the original three-chart
cocycle on the common overlap r≤s≤t. This compares the maps on the
whole common overlap, though the original dense graph is used to
identify each kernel. It is not a construction of the sixth chart. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual
variable (K : Type u) [Field K] [CharZero K]

private theorem graphGamma_partial_inverse (r s : Fin 5) (J : Finset (Fin 4)) (j : Fin 4)
    (hj : j ∈ changingSlots r s) (hJ : j ∈ J) :
    localizedGraphGamma K s J (inverseRatioCoordinate K J j) = originalDenseRatioAt K r j := by
  let a := originalDenseRatioAt K r j
  let b := originalDenseRatioAt K s j
  let v := localizedGraphGamma K s J (inverseRatioCoordinate K J j)
  have ha : a * b = 1 := original_graph_flip_read K r s j hj
  have e := congrArg (localizedGraphGamma K s J) (ratioCoordinate_mul_inverse K J j hJ)
  rw [map_mul, map_one, localizedGraphGamma_X] at e
  have hb : b * v = 1 := e
  change v = a
  calc
    _ = (a * b) * v := by rw [ha, one_mul]
    _ = a * (b * v) := mul_assoc _ _ _
    _ = _ := by rw [hb, mul_one]

theorem graphGamma_partial_transition (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) :
    (localizedGraphGamma K s J).comp (partialAmbientSwitch K J (changingSlots r s)) =
      localizedGraphGamma K r J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change localizedGraphGamma K s J
      (partialAmbientSwitch K J (changingSlots r s) (ambientOpen K J (MvPolynomial.C a))) =
        localizedGraphGamma K r J (ambientOpen K J (MvPolynomial.C a))
    rw [partialAmbientSwitch_C, localizedGraphGamma_C, localizedGraphGamma_C]
  · intro j
    change localizedGraphGamma K s J
      (partialAmbientSwitch K J (changingSlots r s) (ratioCoordinate K J j)) =
        localizedGraphGamma K r J (ratioCoordinate K J j)
    by_cases hj : j ∈ changingSlots r s
    · rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_pos hj, localizedGraphGamma_X]
      exact graphGamma_partial_inverse K r s J j hj (hJ hj)
    · rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_neg hj,
        localizedGraphGamma_X, localizedGraphGamma_X]
      exact (original_graph_fixed_read K r s hrs j hj).symm

private def chartGraphIdeal (r : Fin 5) (J : Finset (Fin 4)) : Ideal (AmbientOverlap K J) :=
  RingHom.ker (localizedGraphGamma K r J)
abbrev CommonGraphOverlap (r : Fin 5) (J : Finset (Fin 4)) :=
  AmbientOverlap K J ⧸ chartGraphIdeal K r J
def commonOverlapMk (r : Fin 5) (J : Finset (Fin 4)) : AmbientOverlap K J →+* CommonGraphOverlap K r J :=
  Ideal.Quotient.mk (chartGraphIdeal K r J)

private theorem partial_switch_in_kernel (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) (a : AmbientOverlap K J) (h : a ∈ chartGraphIdeal K r J) :
    partialAmbientSwitch K J (changingSlots r s) a ∈ chartGraphIdeal K s J := by
  change a ∈ RingHom.ker (localizedGraphGamma K r J) at h
  change partialAmbientSwitch K J (changingSlots r s) a ∈ RingHom.ker (localizedGraphGamma K s J)
  apply RingHom.mem_ker.mpr
  have e := DFunLike.congr_fun (graphGamma_partial_transition K r s hrs J hJ) a
  change localizedGraphGamma K s J (partialAmbientSwitch K J (changingSlots r s) a) =
    localizedGraphGamma K r J a at e
  rw [e]
  exact RingHom.mem_ker.mp h

def commonGraphTransition (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) : CommonGraphOverlap K r J →+* CommonGraphOverlap K s J :=
  Ideal.Quotient.lift (chartGraphIdeal K r J)
    ((commonOverlapMk K s J).comp (partialAmbientSwitch K J (changingSlots r s)))
    (fun a h => Ideal.Quotient.eq_zero_iff_mem.mpr (partial_switch_in_kernel K r s hrs J hJ a h))

theorem commonGraphTransition_mk (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) (a : AmbientOverlap K J) :
    commonGraphTransition K r s hrs J hJ (commonOverlapMk K r J a) =
      commonOverlapMk K s J (partialAmbientSwitch K J (changingSlots r s) a) := by
  simp only [commonGraphTransition, commonOverlapMk, Ideal.Quotient.lift_mk, RingHom.comp_apply]

private theorem r_to_s_subset_r_to_t (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    changingSlots r s ⊆ changingSlots r t := by
  intro j hj
  rw [← changingSlots_append r s t hrs hst]
  exact Finset.mem_union.mpr (Or.inl hj)
private theorem s_to_t_subset_r_to_t (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    changingSlots s t ⊆ changingSlots r t := by
  intro j hj
  rw [← changingSlots_append r s t hrs hst]
  exact Finset.mem_union.mpr (Or.inr hj)

theorem original_graph_triple_cocycle (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    (commonGraphTransition K s t hst (changingSlots r t) (s_to_t_subset_r_to_t r s t hrs hst)).comp
      (commonGraphTransition K r s hrs (changingSlots r t) (r_to_s_subset_r_to_t r s t hrs hst)) =
        commonGraphTransition K r t (hrs.trans hst) (changingSlots r t) (fun _ h => h) := by
  let J := changingSlots r t
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change commonGraphTransition K s t hst J (s_to_t_subset_r_to_t r s t hrs hst)
    (commonGraphTransition K r s hrs J (r_to_s_subset_r_to_t r s t hrs hst)
      (commonOverlapMk K r J a)) =
        commonGraphTransition K r t (hrs.trans hst) J (fun _ h => h) (commonOverlapMk K r J a)
  simp only [commonGraphTransition_mk]
  apply congrArg (commonOverlapMk K t J)
  have e := DFunLike.congr_fun (original_ambient_triple_cocycle K r s t hrs hst) a
  change partialAmbientSwitch K J (changingSlots s t) (partialAmbientSwitch K J (changingSlots r s) a) =
    ambientProjectiveSwitch K J a at e
  rw [e, partialAmbientSwitch_whole]

#print axioms graphGamma_partial_transition
#print axioms commonGraphTransition_mk
#print axioms original_graph_triple_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
