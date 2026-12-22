import D5ActualAffineCBHTraceOrdinaryPathRead

/-! The literal ordinary specialization of the affine path quotient
is surjective on this exact zero-coefficient path object. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
private theorem markedFromCartan_words {R : Type u} [CommRing R] {lam : Option V → R}
    (b : Weyl.Vec R) (h : lam = actualD5AffineMoment b) :
    (∀ a : Edge, (markedFromCartan b h).X a = X lam a) ∧
      (markedFromCartan b h).U = U lam ∧ (markedFromCartan b h).Z = Z lam := by
  subst lam
  exact ⟨fun _ => rfl, rfl, rfl⟩

variable (K : Type u) [Field K] [CharZero K]
local instance : Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)

theorem traceOrdinaryPathRead_ground (a : K) :
    traceOrdinaryPathRead K
        (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) (algebraMap K (ActualCBHAffineTraceBase K) a)) =
      algebraMap K (TraceOrdinaryPi K) a :=
  ((traceOrdinaryPathRead K).commutes _).trans
    (congrArg (algebraMap K (TraceOrdinaryPi K)) ((traceOrdinaryOrigin K).commutes a))

theorem traceOrdinaryPathRead_surjective : Function.Surjective (traceOrdinaryPathRead K) := by
  let lam : Option V → K := fun _ => 0
  intro x
  obtain ⟨y, rfl⟩ := q_surjective lam x
  have hf := traceOrdinaryPathRead_marks K
  have hw := markedFromCartan_words (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K)
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    exact ⟨algebraMap (ActualCBHAffineTraceBase K) (TracePi K) (algebraMap K (ActualCBHAffineTraceBase K) r),
      (traceOrdinaryPathRead_ground K r).trans ((q lam).commutes r).symm⟩
  | grade1 l =>
    cases l with
    | point i =>
      exact ⟨(traceMarked K).E i, (hf.1 i).trans
        (markedFromCartan_E (fun _ : Fin 5 => (0 : K)) (traceOrdinaryZeroMoment K) i)⟩
    | arrow a => exact ⟨(traceMarked K).X a, (hf.2.1 a).trans (hw.1 a)⟩
    | out => exact ⟨(traceMarked K).U, hf.2.2.1.trans hw.2.1⟩
    | back => exact ⟨(traceMarked K).Z, hf.2.2.2.trans hw.2.2⟩
  | mul p q' hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a * b, ?_⟩
    rw [map_mul, ha, hb, map_mul]
  | add p q' hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb, map_add]

#print axioms traceOrdinaryPathRead_ground
#print axioms traceOrdinaryPathRead_surjective
end AffinePresentation
