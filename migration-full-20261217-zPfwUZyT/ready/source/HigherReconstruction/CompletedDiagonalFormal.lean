import HigherReconstruction.CompletedDiagonalCliffordMap
import HigherReconstruction.FormalDiagonalHessian
import HigherReconstruction.FormalShiftDerivatives

/-!
# The completed diagonal of Lemma 2.2 on exact coefficients

S₀ = k[s,s⁻¹][[z,y]], S = S₀[u,u⁻¹]. The exponents of s and u
are independent by their two separate additive monoid algebras.
The odd differential, its curvature, and the equations on creation
and corrected contraction are computed in End of the actual exterior
module over S. No normal-form basis or absolute HH comparison is
assumed. Parity is implemented; full integer grading is not.
-/

namespace HigherReconstruction.CompletedDiagonalFormal

open CompletedDiagonalOperators CompletedDiagonalCliffordMap
open FormalDiagonalHessian FormalDiagonalSubstitution FormalShiftDerivatives
open FormalSeriesPartial KoszulHessian MvPowerSeries

noncomputable section

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

abbrev Coeff (k I : Type*) [CommRing k] := PairSeries (Periodic k) I
abbrev S (k I : Type*) [CommRing k] := Periodic (Coeff k I)
abbrev V (k I : Type*) [CommRing k] := Option I → S k I
abbrev D (k I : Type*) [CommRing k] := Module.Dual (S k I) (V k I)

/-- The inner independent period ratio and outer period have different
coefficient rings. -/
def ratio : Coeff k I := C (AddMonoidAlgebra.single 1 1)
def period : S k I := AddMonoidAlgebra.single 1 1

abbrev put : Coeff k I →+* S k I := algebraMap (Coeff k I) (S k I)

/-- For the paper take F with coefficients k and then use this
coefficient embedding. Allowing F over k[s,s⁻¹] costs no extra premise. -/
def embedPotential (F : MvPowerSeries I k) : MvPowerSeries I (Periodic k) :=
  MvPowerSeries.map (algebraMap k (Periodic k)) F

def aTuple : V k I
  | none => put (1 - ratio)
  | some i => put (z i - y i)

def bTuple (F : MvPowerSeries I (Periodic k)) : V k I
  | none => put (subst y F)
  | some i => put (b (k := k) F i)

def gTuple (F : MvPowerSeries I (Periodic k)) : V k I
  | none => put (subst y F)
  | some i => put (subst y (coordDeriv (R := Periodic k) i F))

def hEntry (F : MvPowerSeries I (Periodic k)) : Option I → Option I → S k I
  | some i, some j => put (hCoeff (k := k) i j F)
  | _, _ => 0

def aDot : D k I := row aTuple

def difference (F : MvPowerSeries I (Periodic k)) : Coeff k I :=
  subst z F - ratio * subst y F

omit [DecidableEq I] in
theorem dot_b (F : MvPowerSeries I (Periodic k)) : aDot (bTuple F) = put (difference F) := by
  have hf := congrArg (put (k := k) (I := I))
    (original_factor (k := k) F (AddMonoidAlgebra.single 1 1))
  rw [aDot, row_apply, Fintype.sum_option]
  simp only [aTuple, bTuple, difference, ratio, map_sub, map_mul, map_add, map_sum, map_one]
    at hf ⊢
  exact hf.symm

/-- The actual Δ differential. -/
def DDelta (F : MvPowerSeries I (Periodic k)) : Ops (S k I) (V k I) :=
  factorization aDot ((period (k := k) (I := I)) • bTuple F)

omit [DecidableEq I] in
/-- Curvature u(F(z)−sF(y)), with the signs and the two periods fixed. -/
theorem DDelta_square (F : MvPowerSeries I (Periodic k)) :
    DDelta F * DDelta F = scalar (period * put (difference F)) := by
  rw [DDelta, factorization_square, map_smul, dot_b, smul_eq_mul]

omit [CharZero k] [DecidableEq I] in
/-- d²=0 on the true End module, derived from the curved square. -/
theorem endDelta_square (F : MvPowerSeries I (Periodic k)) (t : Ops (S k I) (V k I)) :
    delta (DDelta F) (delta (DDelta F) t) = 0 :=
  delta_sq _ _ t

theorem bTuple_decompose (F : MvPowerSeries I (Periodic k)) (i : Option I) :
    bTuple F i = gTuple F i + aDot (hEntry F i) := by
  cases i with
  | none => simp [aDot, row_apply, bTuple, gTuple, hEntry]
  | some i =>
    have hf := congrArg (put (k := k) (I := I)) (b_decomposition (k := k) i F)
    rw [aDot, row_apply, Fintype.sum_option]
    simp only [bTuple, gTuple, hEntry, mul_zero, zero_add, aTuple, map_add, map_sum, map_mul]
      at hf ⊢
    exact hf

def corr (F : MvPowerSeries I (Periodic k)) : D k I →ₗ[S k I] V k I :=
  ∑ i, (LinearMap.applyₗ (R := S k I) (M₂ := S k I) (Pi.single i 1 : V k I)).smulRight (hEntry F i)

omit [CharZero k] in
theorem corr_basis (F : MvPowerSeries I (Periodic k)) (i : Option I) :
    corr F (LinearMap.proj i) = hEntry F i := by
  rw [corr, LinearMap.sum_apply]
  change (∑ j, (Pi.single j 1 : V k I) i • hEntry F j) = hEntry F i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Ne.symm hij]
  · simp

omit [CharZero k] in
/-- d εᵢ = aᵢ as equality between operators. -/
theorem formal_delta_wedge (F : MvPowerSeries I (Periodic k)) (i : Option I) :
    delta (DDelta F) (wedge (Pi.single i 1)) = scalar (aTuple (k := k) i) := by
  rw [DDelta, delta_wedge, aDot, row_basis]

/-- d cᵢ = u gᵢ, for cᵢ induced by the paper's actual divided
differences. -/
theorem formal_delta_corrected (F : MvPowerSeries I (Periodic k)) (i : Option I) :
    delta (DDelta F) (corrected period (corr F) (LinearMap.proj i)) =
      scalar (period * gTuple F i) := by
  rw [DDelta, delta_corrected, map_smul, LinearMap.proj_apply, corr_basis,
    smul_eq_mul, bTuple_decompose, mul_add, add_sub_cancel_right]

omit [CharZero k] in
/-- Exact anti-commutator on corrected contractions, before any
completion-to-diagonal reduction. -/
theorem formal_correctedCAR (F : MvPowerSeries I (Periodic k)) (i j : Option I) :
    corrected period (corr F) (LinearMap.proj i) *
        corrected period (corr F) (LinearMap.proj j) +
      corrected period (corr F) (LinearMap.proj j) *
        corrected period (corr F) (LinearMap.proj i) =
      scalar (-period * (hEntry F i j + hEntry F j i)) := by
  rw [correctedCAR, corr_basis, corr_basis, LinearMap.proj_apply, LinearMap.proj_apply, add_comm]

omit [CharZero k] in
/-- A chain map into the actual algebra. Its quasi-isomorphism is
not stated or assumed. -/
theorem formal_represent_chain (F : MvPowerSeries I (Periodic k)) (x : Mixed period (corr F)) :
    delta (DDelta F) (represent period (corr F) x) =
      represent period (corr F)
        (CliffordAlgebra.contractLeft (weight period (corr F) aDot ((period (k := k) (I := I)) • bTuple F)) x) :=
  represent_chain _ _ _ _ x

#print axioms dot_b
#print axioms DDelta_square
#print axioms endDelta_square
#print axioms bTuple_decompose
#print axioms formal_delta_wedge
#print axioms formal_delta_corrected
#print axioms formal_correctedCAR
#print axioms formal_represent_chain

end

end HigherReconstruction.CompletedDiagonalFormal
