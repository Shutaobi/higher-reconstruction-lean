import D5ActualKMSelectedFiniteMomentWallTest
import Mathlib.RingTheory.Localization.FractionRing

/-! Over a literal generic test field of the same selected wall,
an actual CBH finite-vertex trace relation with nonnegative integer
dimension vector forces all indices except the selected one to vanish.
No finite-root classification is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev ActualKMSelectedMomentTestField := FractionRing (MvPolynomial (Fin 5) K)

def actualKMSelectedFiniteMomentWallFieldRead (j : Fin 5) :
    ActualKMSelectedFiniteMomentWallBase K j →+* ActualKMSelectedMomentTestField K :=
  (algebraMap (MvPolynomial (Fin 5) K) (ActualKMSelectedMomentTestField K)).comp
    (actualKMSelectedFiniteMomentWallTest K j)

theorem actualKMSelectedFiniteMomentWallFieldRead_moment (j k : Fin 5) :
    actualKMSelectedFiniteMomentWallFieldRead K j
      (Ideal.Quotient.mk (actualKMSelectedFiniteMomentWallIdeal K j) (originalKMExtendedMoment K (some k))) =
    algebraMap (MvPolynomial (Fin 5) K) (ActualKMSelectedMomentTestField K)
      (actualKMMomentMask K j (MvPolynomial.X k)) :=
  congrArg (fun f : MvPolynomial (Fin 5) K =>
    algebraMap (MvPolynomial (Fin 5) K) (ActualKMSelectedMomentTestField K) f)
    ((actualKMSelectedFiniteMomentWallTest_read K j _).trans (actualKMSelectedFiniteMomentWallTestRaw_reads K j k))

theorem actualKMSelectedFiniteMomentWallField_trace_support (j : Fin 5) (d : Fin 5 → ℕ)
    (h : ∑ k : Fin 5, (d k : ActualKMSelectedMomentTestField K) *
      actualKMSelectedFiniteMomentWallFieldRead K j
        (Ideal.Quotient.mk (actualKMSelectedFiniteMomentWallIdeal K j) (originalKMExtendedMoment K (some k))) = 0)
    (k : Fin 5) (hk : k ≠ j) : d k = 0 := by
  let P := MvPolynomial (Fin 5) K
  let F := ActualKMSelectedMomentTestField K
  let f : P →+* F := algebraMap P F
  have hn (n : ℕ) : f (MvPolynomial.C (n : K)) = (n : F) := by
    rw [map_natCast, map_natCast]
  have hf (i : Fin 5) :
      actualKMSelectedFiniteMomentWallFieldRead K j
        (Ideal.Quotient.mk (actualKMSelectedFiniteMomentWallIdeal K j) (originalKMExtendedMoment K (some i))) =
      f (actualKMMomentMask K j (MvPolynomial.X i)) :=
    actualKMSelectedFiniteMomentWallFieldRead_moment K j i
  have hp : (∑ i : Fin 5, MvPolynomial.C (d i : K) * actualKMMomentMask K j (MvPolynomial.X i)) = 0 := by
    apply (IsFractionRing.injective P F)
    change f (∑ i : Fin 5, MvPolynomial.C (d i : K) * actualKMMomentMask K j (MvPolynomial.X i)) = f 0
    simpa only [map_sum, map_mul, hn, hf, map_zero] using h
  exact Nat.cast_eq_zero.mp (actualKMMomentMask_trace_support K j (fun i => (d i : K)) hp k hk)

#print axioms actualKMSelectedFiniteMomentWallFieldRead_moment
#print axioms actualKMSelectedFiniteMomentWallField_trace_support
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
