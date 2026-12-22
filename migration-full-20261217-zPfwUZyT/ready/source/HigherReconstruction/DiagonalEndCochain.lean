import HigherReconstruction.DiagonalFactorizationDegree

/-!
# Integer-graded End(Δ) inside the actual formal-diagonal operators

The carrier in degree n is a genuine S₀-submodule of the original S-linear
endomorphisms. Its differential is the restriction of the original delta,
not a substitute differential on a vector space of the right dimension.
The independent parameters s and u remain unchanged.
-/

namespace HigherReconstruction.DiagonalEnd
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorFiniteBasis
open CompletedDiagonalFormal DiagonalWeights DiagonalTower KoszulHessian

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]

abbrev extB (k : Type u) (I : Type v) [Field k] [Fintype I] :=
  exteriorPiBasis (S k I) (Option I)

abbrev deg (n : ℤ) (t : Ops (S k I) (V k I)) :=
  degree (extB k I) (weight (Fintype.card (Option I))) n t

abbrev slice (k : Type u) (I : Type v) [Field k] [Fintype I] (n : ℤ) :=
  piece (extB k I) (weight (Fintype.card (Option I))) n

theorem const_a : constDual (aDot (k := k) (I := I)) := by
  intro x hx
  rw [aDot, row_apply]
  apply Mono.sum
  intro i
  have ha : Mono 0 (aTuple (k := k) i) := by
    cases i with
    | none => exact Mono.base _
    | some i => exact Mono.base _
  exact ha.mul (hx i)

variable (F : MvPowerSeries I (Periodic k))

theorem wedge_coeff (i : Option I) :
    Mono 2 ((period (k := k) (I := I) • bTuple F) i) := by
  rw [Pi.smul_apply, smul_eq_mul]
  have hu : Mono 2 (period (k := k) (I := I)) := Mono.single _ _ (by decide)
  have hb : Mono 0 (bTuple F i) := by
    cases i with
    | none => exact Mono.base _
    | some i => exact Mono.base _
  exact hu.mul hb

theorem dDelta_degree : deg 1 (DDelta F) := factorization_pi _ _ const_a (wedge_coeff F)

theorem parity_degree (n : ℤ) (t : Ops (S k I) (V k I)) (ht : deg n t) : deg n (parity t) := by
  have h := grading_pi (Coeff k I) (Option I)
  have h' := (h.mul ht).mul h
  rw [zero_add, add_zero] at h'
  exact h'

theorem delta_degree (n : ℤ) (t : Ops (S k I) (V k I)) (ht : deg n t) :
    deg (n+1) (delta (DDelta F) t) := by
  have h := (dDelta_degree F).mul ht
  rw [add_comm 1 n] at h
  exact h.sub ((parity_degree n t ht).mul (dDelta_degree F))

def differential (n : ℤ) : slice k I n →ₗ[Coeff k I] slice k I (n+1) :=
  LinearMap.codRestrict (slice k I (n+1))
    (((delta (DDelta F)).restrictScalars (Coeff k I)).comp (slice k I n).subtype)
    (fun x => delta_degree F n x.val x.property)

def endComplex : Cochain.{max u v, max u v} (Coeff k I) where
  X n := slice k I n
  d := differential F
  dd _ x := Subtype.ext (endDelta_square F x.val)

theorem endComplex_apply (n : ℤ) (x : (endComplex F).X n) :
    ((endComplex F).d n x).val = delta (DDelta F) x.val := rfl

def endBasis : Based.{max u v, max u v, 0} (endComplex F) where
  idx n := Slot (weight (Fintype.card (Option I))) n
  finite _ := by classical exact Fintype.ofFinite _
  basis n := pieceBasis (extB k I) (weight (Fintype.card (Option I))) n

/-- Homogeneous composition is the original operator composition. -/
def compose {n m : ℤ} (x : slice k I n) (y : slice k I m) : slice k I (n+m) :=
  ⟨x.val * y.val, degree.mul x.property y.property⟩

theorem compose_delta {n m : ℤ} (x : slice k I n) (y : slice k I m) :
    (differential F _ (compose x y)).val =
      (differential F n x).val * y.val + parity x.val * (differential F m y).val :=
  delta_mul _ _ _

#print axioms dDelta_degree
#print axioms delta_degree
#print axioms endComplex
#print axioms endBasis
#print axioms compose_delta

end
end HigherReconstruction.DiagonalEnd

