import D5ActualFiniteRetractLocalization
import D5ActualFreeEndTraceScalarRead

/-! Matrix trace on the same projective module commutes with an
actual localization reading both endomorphisms on the same
section numerators. No matched choice of an independent free
basis on the target is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w x
variable {R : Type u} {A : Type v} {M : Type w} {N : Type x}
  [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module A N] [IsScalarTower R A N]

theorem actualFiniteRetractTrace_reads_localization
    (P : ActualFiniteRetract R M) {r : M →ₗ[R] N}
    (Q : ActualFiniteRetractLocalizedOver (A := A) P r)
    (f g : Module.End R M) (F G : Module.End A N)
    (readF : ∀ x, F (r x) = r (f x)) (readG : ∀ x, G (r x) = r (g x)) :
    algebraMap R A (P.traceForm f g) = Q.toRetract.traceForm F G := by
  rw [ActualFiniteRetract.traceForm_reads, ActualFiniteRetract.traceForm_reads]
  change algebraMap R A (Matrix.trace (actualFreeEndMatrixEquiv
      (actualEndSandwich P.inclusion P.projection (g * f)))) =
    Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich Q.inclusion Q.projection (G * F)))
  apply actualFreeEndTrace_reads_scalars (algebraMap R A)
  intro i j
  let z : Fin P.size → R := Pi.single j 1
  let a : Fin P.size → A := Pi.single j 1
  have unitRead : (fun k => algebraMap R A (z k)) = a := by
    funext k
    change algebraMap R A ((Pi.single j (1 : R) : Fin P.size → R) k) =
      (Pi.single j (1 : A) : Fin P.size → A) k
    by_cases h : k = j
    · subst k
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  have pRead : Q.projection a = r (P.projection z) := by
    have e := Q.readProjection z
    rw [unitRead] at e
    exact e
  change algebraMap R A (P.inclusion (g (f (P.projection z))) i) =
    Q.inclusion (G (F (Q.projection a))) i
  rw [pRead, readF, readG]
  exact (Q.readInclusion (g (f (P.projection z))) i).symm

#print axioms actualFiniteRetractTrace_reads_localization
end HigherReconstruction.D5ActualAffine
end
