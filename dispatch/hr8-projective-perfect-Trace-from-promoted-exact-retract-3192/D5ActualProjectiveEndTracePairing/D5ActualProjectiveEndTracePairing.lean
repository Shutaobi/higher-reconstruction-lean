import D5ActualSelfAdjointRetractPairing
import D5ActualFreeEndTracePairing

/-! On the actual endomorphism ring of a direct summand of a finite
free module, a matrix corner projector is trace-self-adjoint.
Hence its genuine End has perfect trace pairing with no freeness
assumption for the summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w v'
variable {R : Type u} {M : Type v} {L : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup L] [Module R L]

def actualEndSandwich (i : M →ₗ[R] L) (p : L →ₗ[R] M) :
    Module.End R M →ₗ[R] Module.End R L where
  toFun f := i.comp (f.comp p)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    exact i.map_add (f (p x)) (g (p x))
  map_smul' r f := by
    apply LinearMap.ext
    intro x
    exact i.map_smul r (f (p x))

theorem actualEndSandwich_split
    (i : M →ₗ[R] L) (p : L →ₗ[R] M) (split : p.comp i = LinearMap.id) :
    (actualEndSandwich p i).comp (actualEndSandwich i p) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  have hp (a : M) : p (i a) = a := LinearMap.congr_fun split a
  change p (i (f (p (i x)))) = f x
  rw [hp x, hp (f x)]

section FiniteFree
variable {I : Type v'} [Fintype I] [DecidableEq I]

theorem actualEndSandwich_trace_selfAdjoint
    (i : M →ₗ[R] (I → R)) (p : (I → R) →ₗ[R] M)
    (x y : Module.End R (I → R)) :
    actualFreeEndTracePairing (R := R) (I := I)
      (actualEndSandwich (R := R) i p (actualEndSandwich (R := R) p i x)) y =
      actualFreeEndTracePairing (R := R) (I := I) x
        (actualEndSandwich (R := R) i p (actualEndSandwich (R := R) p i y)) := by
  let e : Module.End R (I → R) := i.comp p
  let A := actualFreeEndMatrixEquiv (R := R) (I := I)
  have corner (f : Module.End R (I → R)) :
      actualEndSandwich i p (actualEndSandwich p i f) = e * f * e := rfl
  calc
    _ = Matrix.trace (A y * A (e * x * e)) := by
      rw [corner]
      exact actualFreeEndTracePairing_reads _ _
    _ = Matrix.trace ((A y * A e * A x) * A e) := by
      simp only [map_mul, mul_assoc]
    _ = Matrix.trace (A e * (A y * A e * A x)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (A (e * y * e) * A x) := by
      simp only [map_mul, mul_assoc]
    _ = _ := by
      rw [corner]
      exact (actualFreeEndTracePairing_reads _ _).symm

def actualEndTracePairingOfFreeRetract
    (i : M →ₗ[R] (I → R)) (p : (I → R) →ₗ[R] M) (split : p.comp i = LinearMap.id) :
    Module.End R M ≃ₗ[R] Module.Dual R (Module.End R M) :=
  actualSelfAdjointRetract_pairing (R := R) (actualFreeEndTracePairing (R := R) (I := I))
    (actualEndSandwich i p) (actualEndSandwich p i)
    (actualEndSandwich_split i p split) (actualEndSandwich_trace_selfAdjoint i p)

theorem actualEndTracePairingOfFreeRetract_reads
    (i : M →ₗ[R] (I → R)) (p : (I → R) →ₗ[R] M) (split : p.comp i = LinearMap.id)
    (f g : Module.End R M) :
    actualEndTracePairingOfFreeRetract i p split f g =
      Matrix.trace (actualFreeEndMatrixEquiv (R := R) (I := I) (actualEndSandwich i p g) *
        actualFreeEndMatrixEquiv (R := R) (I := I) (actualEndSandwich i p f)) := by
  unfold actualEndTracePairingOfFreeRetract
  rw [actualSelfAdjointRetract_pairing_reads, actualFreeEndTracePairing_reads]

#print axioms actualEndSandwich_split
#print axioms actualEndSandwich_trace_selfAdjoint
#print axioms actualEndTracePairingOfFreeRetract
#print axioms actualEndTracePairingOfFreeRetract_reads
end FiniteFree
end HigherReconstruction.D5ActualAffine
end
