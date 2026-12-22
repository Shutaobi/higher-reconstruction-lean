import D5ActualMvPolynomialRelativeJet
import D5GeoKMUniversalResidualOldMap

/-! First-order directions on the actual five old-v pivot
charts, keeping the five Cartan roots fixed. The normalized
old v is p*q-b_r (ell_r=v+b_r), not p*q+b_r.
The first jet descends through the actual defining relation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]
variable (r : Fin 5)

local instance residualJetRing : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

abbrev PivotSqZero := TrivSqZeroExt (EAt K r) (EAt K r)

def residualPivotV : EAt K r := eAtCoeff K r (MvPolynomial.X none)

theorem residualPivotV_reads :
    residualPivotV K r = pAt K r * qAt K r - eAtCoeff K r (MvPolynomial.X (some r)) := by
  rw [universal_residual_pq K r]
  change eAtCoeff K r (MvPolynomial.X none) =
    eAtCoeff K r (MvPolynomial.X none + MvPolynomial.X (some r)) -
      eAtCoeff K r (MvPolynomial.X (some r))
  rw [map_add, add_sub_cancel_right]

theorem residualPivotV_reads_original :
    oldToResidual K r (oldVCoeff K (MvPolynomial.X none)) = residualPivotV K r :=
  oldToResidual_C K r _

private def residualCartanIncrements (w : EAt K r) : Option (Fin 5) → EAt K r
  | none => w
  | some _ => 0

def residualCartanRelativeJet (w : EAt K r) : Cartan K →+* PivotSqZero K r :=
  actualMvJet (eAtCoeff K r) (residualCartanIncrements K r w)

theorem residualCartanRelativeJet_ell (w : EAt K r) :
    residualCartanRelativeJet K r w (ell K r) = (eAtCoeff K r (ell K r), w) := by
  apply TrivSqZeroExt.ext
  · exact actualMvJet_fst _ _ _
  · let F : Cartan K →+* PivotSqZero K r :=
      actualMvJet (eAtCoeff K r) (residualCartanIncrements K r w)
    let x : Cartan K := MvPolynomial.X none
    let y : Cartan K := MvPolynomial.X (some r)
    have hx : (F x).snd = w := congrArg TrivSqZeroExt.snd
      (actualMvJet_X (eAtCoeff K r) (residualCartanIncrements K r w) none)
    have hy : (F y).snd = 0 := congrArg TrivSqZeroExt.snd
      (actualMvJet_X (eAtCoeff K r) (residualCartanIncrements K r w) (some r))
    exact (congrArg TrivSqZeroExt.snd (F.map_add x y)).trans
      ((TrivSqZeroExt.snd_add (F x) (F y)).trans
        ((congrArg₂ (fun a b : EAt K r => a + b) hx hy).trans (add_zero w)))

def residualPivotRelativeVelocity (dp dq : EAt K r) : EAt K r :=
  qAt K r * dp + pAt K r * dq

private def residualPivotRawJet (dp dq : EAt K r) : PivotPoly K →+* PivotSqZero K r :=
  MvPolynomial.eval₂Hom (residualCartanRelativeJet K r (residualPivotRelativeVelocity K r dp dq))
    (fun b => if b then (qAt K r, dq) else (pAt K r, dp))

private theorem residualPivotRawJet_C (dp dq : EAt K r) (a : Cartan K) :
    residualPivotRawJet K r dp dq (MvPolynomial.C a) =
      residualCartanRelativeJet K r (residualPivotRelativeVelocity K r dp dq) a := by
  simp only [residualPivotRawJet, MvPolynomial.eval₂Hom_C]

private theorem residualPivotRawJet_P (dp dq : EAt K r) :
    residualPivotRawJet K r dp dq (MvPolynomial.X false) = (pAt K r,dp) := by
  simp [residualPivotRawJet, MvPolynomial.eval₂Hom_X']

private theorem residualPivotRawJet_Q (dp dq : EAt K r) :
    residualPivotRawJet K r dp dq (MvPolynomial.X true) = (qAt K r,dq) := by
  simp [residualPivotRawJet, MvPolynomial.eval₂Hom_X']

private theorem residualPivotRawJet_kills (dp dq : EAt K r) :
    pivotAtIdeal K r ≤ RingHom.ker (residualPivotRawJet K r dp dq) := by
  apply Ideal.span_le.mpr
  intro z hz
  have gen : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K r) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  let F : PivotPoly K →+* PivotSqZero K r := residualPivotRawJet K r dp dq
  let P : PivotSqZero K r := (pAt K r,dp)
  let Q : PivotSqZero K r := (qAt K r,dq)
  let L : PivotSqZero K r := (eAtCoeff K r (ell K r),residualPivotRelativeVelocity K r dp dq)
  have hP : F (MvPolynomial.X false) = P := residualPivotRawJet_P K r dp dq
  have hQ : F (MvPolynomial.X true) = Q := residualPivotRawJet_Q K r dp dq
  have hC : F (MvPolynomial.C (ell K r)) = L :=
    (residualPivotRawJet_C K r dp dq (ell K r)).trans
      (residualCartanRelativeJet_ell K r (residualPivotRelativeVelocity K r dp dq))
  have hpq : P * Q = L := by
    apply TrivSqZeroExt.ext
    · exact universal_residual_pq K r
    · exact (actualJet_snd_mul (A := EAt K r) (x := P) (y := Q)).trans
        (add_comm (pAt K r * dq) (qAt K r * dp))
  have hprod : F (MvPolynomial.X false * MvPolynomial.X true) = L :=
    (F.map_mul _ _).trans ((congrArg₂ (fun a b : PivotSqZero K r => a * b) hP hQ).trans hpq)
  exact (F.map_sub _ _).trans (sub_eq_zero.mpr (hprod.trans hC.symm))

def residualPivotRelativeJet (dp dq : EAt K r) : EAt K r →+* PivotSqZero K r :=
  Ideal.Quotient.lift (pivotAtIdeal K r) (residualPivotRawJet K r dp dq)
    (fun _ h => RingHom.mem_ker.mp (residualPivotRawJet_kills K r dp dq h))

theorem residualPivotRelativeJet_C (dp dq : EAt K r) (a : Cartan K) :
    residualPivotRelativeJet K r dp dq (eAtCoeff K r a) =
      residualCartanRelativeJet K r (residualPivotRelativeVelocity K r dp dq) a := by
  change residualPivotRelativeJet K r dp dq (eAtMk K r (MvPolynomial.C a)) = _
  simpa only [residualPivotRelativeJet, eAtMk, Ideal.Quotient.lift_mk] using residualPivotRawJet_C K r dp dq a

theorem residualPivotRelativeJet_P (dp dq : EAt K r) :
    residualPivotRelativeJet K r dp dq (pAt K r) = (pAt K r,dp) := by
  change residualPivotRelativeJet K r dp dq (eAtMk K r (MvPolynomial.X false)) = _
  simpa only [residualPivotRelativeJet, eAtMk, Ideal.Quotient.lift_mk] using residualPivotRawJet_P K r dp dq

theorem residualPivotRelativeJet_Q (dp dq : EAt K r) :
    residualPivotRelativeJet K r dp dq (qAt K r) = (qAt K r,dq) := by
  change residualPivotRelativeJet K r dp dq (eAtMk K r (MvPolynomial.X true)) = _
  simpa only [residualPivotRelativeJet, eAtMk, Ideal.Quotient.lift_mk] using residualPivotRawJet_Q K r dp dq

theorem residualPivotRelativeJet_V (dp dq : EAt K r) :
    residualPivotRelativeJet K r dp dq (residualPivotV K r) =
      (residualPivotV K r, residualPivotRelativeVelocity K r dp dq) := by
  unfold residualPivotV
  rw [residualPivotRelativeJet_C]
  exact actualMvJet_X _ _ _

theorem residualPivotRelativeJet_root_fixed (dp dq : EAt K r) (j : Fin 5) :
    residualPivotRelativeJet K r dp dq (eAtCoeff K r (MvPolynomial.X (some j))) =
      TrivSqZeroExt.inl (eAtCoeff K r (MvPolynomial.X (some j))) := by
  rw [residualPivotRelativeJet_C]
  exact actualMvJet_X _ _ _

#print axioms residualPivotV_reads
#print axioms residualPivotV_reads_original
#print axioms residualCartanRelativeJet_ell
#print axioms residualPivotRelativeJet
#print axioms residualPivotRelativeJet_C
#print axioms residualPivotRelativeJet_P
#print axioms residualPivotRelativeJet_Q
#print axioms residualPivotRelativeJet_V
#print axioms residualPivotRelativeJet_root_fixed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
