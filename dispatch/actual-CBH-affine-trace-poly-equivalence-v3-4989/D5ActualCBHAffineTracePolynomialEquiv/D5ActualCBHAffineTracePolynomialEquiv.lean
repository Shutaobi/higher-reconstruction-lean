import D5ActualCBHAffineTraceBase

/-! The affine relation eliminates exactly the extending coordinate.
The reverse map is the actual class of each finite coordinate,
so all six displayed affine coordinate readings are retained. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def actualCBHTraceFiniteInto : OriginalParameters K →+* ActualCBHAffineTraceBase K :=
  MvPolynomial.eval₂Hom ((actualCBHTraceClass K).comp MvPolynomial.C)
    (fun j => actualCBHTraceClass K (MvPolynomial.X (some j)))

private theorem actualCBHTraceFiniteInto_X (j : Fin 5) :
    actualCBHTraceFiniteInto K (MvPolynomial.X j) = actualCBHTraceClass K (MvPolynomial.X (some j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem actualCBHTraceFiniteInto_C (a : K) :
    actualCBHTraceFiniteInto K (MvPolynomial.C a) = actualCBHTraceClass K (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem actualCBHTraceClass_extending :
    actualCBHTraceClass K (MvPolynomial.X none) =
      -(actualD5FiniteTraceSum (fun j => actualCBHTraceClass K (MvPolynomial.X (some j)))) := by
  have h : actualCBHTraceClass K (actualCBHAffineTraceEquation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [actualCBHAffineTraceEquation, map_add, actualD5FiniteTraceSum_map] at h
  let q := actualD5FiniteTraceSum (fun j => actualCBHTraceClass K (MvPolynomial.X (some j)))
  change actualCBHTraceClass K (MvPolynomial.X none) + q = 0 at h
  calc
    _ = (actualCBHTraceClass K (MvPolynomial.X none) + q) - q := (add_sub_cancel_right _ _).symm
    _ = 0 - q := congrArg (· - q) h
    _ = _ := zero_sub _

private theorem actualCBHTraceEliminateFiniteInto :
    (actualCBHTraceEliminate K).comp (actualCBHTraceFiniteInto K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, actualCBHTraceFiniteInto_C, actualCBHTraceEliminate_class,
      actualCBHTraceSimplification_C, RingHom.id_apply]
  · intro j
    rw [RingHom.comp_apply, actualCBHTraceFiniteInto_X, actualCBHTraceEliminate_class,
      actualCBHTraceSimplification_X, RingHom.id_apply]
    rfl

private theorem actualCBHTraceFiniteIntoEliminate :
    (actualCBHTraceFiniteInto K).comp (actualCBHTraceEliminate K) = RingHom.id _ := by
  let I := actualCBHTraceFiniteInto K
  let E := actualCBHTraceEliminate K
  let q := actualCBHTraceClass K
  have read : (I.comp E).comp q = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change I (E (q (MvPolynomial.C a))) = q (MvPolynomial.C a)
      rw [actualCBHTraceEliminate_class, actualCBHTraceSimplification_C, actualCBHTraceFiniteInto_C]
    · intro v
      change I (E (q (MvPolynomial.X v))) = q (MvPolynomial.X v)
      rw [actualCBHTraceEliminate_class, actualCBHTraceSimplification_X]
      cases v with
      | some j => exact actualCBHTraceFiniteInto_X K j
      | none =>
        change I (-(actualD5FiniteTraceSum MvPolynomial.X)) = q (MvPolynomial.X none)
        rw [map_neg, actualD5FiniteTraceSum_map]
        have hf : I ∘ MvPolynomial.X = fun j : Fin 5 => q (MvPolynomial.X (some j)) :=
          funext (actualCBHTraceFiniteInto_X K)
        rw [hf]
        exact (actualCBHTraceClass_extending K).symm
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun read y

def actualCBHTraceEliminateEquiv : ActualCBHAffineTraceBase K ≃+* OriginalParameters K :=
  RingEquiv.ofBijective (actualCBHTraceEliminate K) ⟨
    (show Function.LeftInverse (actualCBHTraceFiniteInto K) (actualCBHTraceEliminate K) from
      fun x => DFunLike.congr_fun (actualCBHTraceFiniteIntoEliminate K) x).injective,
    (show Function.RightInverse (actualCBHTraceFiniteInto K) (actualCBHTraceEliminate K) from
      fun x => DFunLike.congr_fun (actualCBHTraceEliminateFiniteInto K) x).surjective⟩

theorem actualCBHTraceEliminateEquiv_reads (v : Option (Fin 5)) :
    actualCBHTraceEliminateEquiv K (actualCBHTraceClass K (MvPolynomial.X v)) =
      actualCBHTraceSimplificationCoefficient K v :=
  (actualCBHTraceEliminate_class K _).trans (actualCBHTraceSimplification_X K v)

#print axioms actualCBHTraceClass_extending
#print axioms actualCBHTraceEliminateFiniteInto
#print axioms actualCBHTraceFiniteIntoEliminate
#print axioms actualCBHTraceEliminateEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
