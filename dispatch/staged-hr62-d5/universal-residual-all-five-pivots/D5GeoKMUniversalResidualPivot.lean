import D5GeoKMW4UniversalRatioGeneration

/-! The universal residual pivot ring at an arbitrary index r. This proves
that removing the *actual original* P_v is an injection on every pivot
presentation before base change. In particular, it applies at W₄ with
exactly the old quotient ring and denominator, not an isomorphic copy.
No claim here about schematic closure after a base change, original chart
covers, or the global scheme. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [CommRing K]

/-- The residual pivot indexed by r∈{0,…,4}, with original letter ℓ_(r+1). -/
def pivotAtIdeal (r : Fin 5) : Ideal (PivotPoly K) :=
  Ideal.span ({(MvPolynomial.X false : PivotPoly K) * (MvPolynomial.X true : PivotPoly K) -
    (MvPolynomial.C (ell K r) : PivotPoly K)} : Set (PivotPoly K))
abbrev EAt (r : Fin 5) := PivotPoly K ⧸ pivotAtIdeal K r
def eAtMk (r : Fin 5) : PivotPoly K →+* EAt K r := Ideal.Quotient.mk (pivotAtIdeal K r)
def eAtCoeff (r : Fin 5) : Cartan K →+* EAt K r := (eAtMk K r).comp MvPolynomial.C
def pAt (r : Fin 5) : EAt K r := eAtMk K r (MvPolynomial.X false)
def qAt (r : Fin 5) : EAt K r := eAtMk K r (MvPolynomial.X true)
abbrev EAtDense (r : Fin 5) := Localization.Away (eAtCoeff K r (vProduct K))

theorem universal_residual_pq (r : Fin 5) : pAt K r * qAt K r = eAtCoeff K r (ell K r) := by
  apply sub_eq_zero.mp
  change eAtMk K r (MvPolynomial.X false) * eAtMk K r (MvPolynomial.X true) -
    eAtMk K r (MvPolynomial.C (ell K r)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

abbrev EFree := MvPolynomial (Sum (Fin 5) Bool) K

section EachPivot
variable (r : Fin 5)
private abbrev freeB (j : Fin 5) : EFree K := MvPolynomial.X (Sum.inl j)
private abbrev freePQ (j : Bool) : EFree K := MvPolynomial.X (Sum.inr j)
private def elimCartanVar : Option (Fin 5) → EFree K
  | none => freePQ K false * freePQ K true - freeB K r
  | some j => freeB K j
private def elimCartan : Cartan K →+* EFree K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (elimCartanVar K r)
private theorem elimCartan_C (a : K) :
    elimCartan K r (MvPolynomial.C a) = MvPolynomial.C a := by
  simp only [elimCartan, MvPolynomial.eval₂Hom_C]
private theorem elimCartan_X (j : Option (Fin 5)) :
    elimCartan K r (MvPolynomial.X j) = elimCartanVar K r j := by
  simp only [elimCartan, MvPolynomial.eval₂Hom_X']
private theorem elimCartan_ell : elimCartan K r (ell K r) = freePQ K false * freePQ K true := by
  simp only [ell, map_add, elimCartan_X, elimCartanVar, sub_add_cancel]

private def elimRaw : PivotPoly K →+* EFree K :=
  MvPolynomial.eval₂Hom (elimCartan K r) (freePQ K)
private theorem elimRaw_C (a : Cartan K) :
    elimRaw K r (MvPolynomial.C a) = elimCartan K r a := by
  simp only [elimRaw, MvPolynomial.eval₂Hom_C]
private theorem elimRaw_X (j : Bool) :
    elimRaw K r (MvPolynomial.X j) = freePQ K j := by
  simp only [elimRaw, MvPolynomial.eval₂Hom_X']
private theorem elimRaw_kills : pivotAtIdeal K r ≤ RingHom.ker (elimRaw K r) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K r) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [(elimRaw K r).map_sub, (elimRaw K r).map_mul, elimRaw_X, elimRaw_C,
    elimCartan_ell, sub_self]

private def elimForward : EAt K r →+* EFree K :=
  Ideal.Quotient.lift (pivotAtIdeal K r) (elimRaw K r)
    (fun _ h => RingHom.mem_ker.mp (elimRaw_kills K r h))
private theorem elimForward_C (a : Cartan K) :
    elimForward K r (eAtCoeff K r a) = elimCartan K r a := by
  simpa only [elimForward, eAtCoeff, RingHom.comp_apply, eAtMk, Ideal.Quotient.lift_mk]
    using elimRaw_C K r a
private theorem elimForward_P : elimForward K r (pAt K r) = freePQ K false := by
  simpa only [elimForward, pAt, eAtMk, Ideal.Quotient.lift_mk] using elimRaw_X K r false
private theorem elimForward_Q : elimForward K r (qAt K r) = freePQ K true := by
  simpa only [elimForward, qAt, eAtMk, Ideal.Quotient.lift_mk] using elimRaw_X K r true

private def elimBackVar : Sum (Fin 5) Bool → EAt K r
  | .inl j => eAtCoeff K r (MvPolynomial.X (some j))
  | .inr false => pAt K r
  | .inr true => qAt K r
private def elimBackward : EFree K →+* EAt K r :=
  MvPolynomial.eval₂Hom ((eAtCoeff K r).comp MvPolynomial.C) (elimBackVar K r)
private theorem elimBackward_C (a : K) :
    elimBackward K r (MvPolynomial.C a) = eAtCoeff K r (MvPolynomial.C a) := by
  simp only [elimBackward, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
private theorem elimBackward_X (j : Sum (Fin 5) Bool) :
    elimBackward K r (MvPolynomial.X j) = elimBackVar K r j := by
  simp only [elimBackward, MvPolynomial.eval₂Hom_X']

private theorem elimBackward_cartan (a : Cartan K) :
    elimBackward K r (elimCartan K r a) = eAtCoeff K r a := by
  have hh : (elimBackward K r).comp (elimCartan K r) = eAtCoeff K r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change elimBackward K r (elimCartan K r (MvPolynomial.C c)) =
        eAtCoeff K r (MvPolynomial.C c)
      rw [elimCartan_C, elimBackward_C]
    · intro j
      cases j with
      | none =>
        change elimBackward K r (elimCartan K r (MvPolynomial.X none)) =
        eAtCoeff K r (MvPolynomial.X none)
        rw [elimCartan_X]
        change elimBackward K r (freePQ K false * freePQ K true - freeB K r) =
          eAtCoeff K r (MvPolynomial.X none)
        simp only [(elimBackward K r).map_sub, (elimBackward K r).map_mul, elimBackward_X, elimBackVar]
        rw [universal_residual_pq K r]
        change eAtCoeff K r (MvPolynomial.X none + MvPolynomial.X (some r)) -
          eAtCoeff K r (MvPolynomial.X (some r)) = _
        rw [(eAtCoeff K r).map_add, add_sub_cancel_right]
      | some j =>
        change elimBackward K r (elimCartan K r (MvPolynomial.X (some j))) =
        eAtCoeff K r (MvPolynomial.X (some j))
        simp only [elimCartan_X, elimCartanVar, elimBackward_X, elimBackVar]
  exact congrArg (fun f : Cartan K →+* EAt K r => f a) hh

private theorem elimToBack : (elimForward K r).comp (elimBackward K r) = RingHom.id (EFree K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change elimForward K r (elimBackward K r (MvPolynomial.C a)) = MvPolynomial.C a
    rw [elimBackward_C, elimForward_C, elimCartan_C]
  · intro j
    cases j with
    | inl j =>
      change elimForward K r (elimBackward K r (MvPolynomial.X (Sum.inl j))) = freeB K j
      simp only [elimBackward_X, elimBackVar, elimForward_C, elimCartan_X, elimCartanVar]
    | inr j =>
      cases j
      · change elimForward K r (elimBackward K r (MvPolynomial.X (Sum.inr false))) = freePQ K false
        simp only [elimBackward_X, elimBackVar, elimForward_P]
      · change elimForward K r (elimBackward K r (MvPolynomial.X (Sum.inr true))) = freePQ K true
        simp only [elimBackward_X, elimBackVar, elimForward_Q]
private theorem elimBackTo : (elimBackward K r).comp (elimForward K r) = RingHom.id (EAt K r) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change elimBackward K r (elimForward K r (eAtCoeff K r a)) = eAtCoeff K r a
    rw [elimForward_C, elimBackward_cartan]
  · intro j
    cases j
    · change elimBackward K r (elimForward K r (pAt K r)) = pAt K r
      simp only [elimForward_P, elimBackward_X, elimBackVar]
    · change elimBackward K r (elimForward K r (qAt K r)) = qAt K r
      simp only [elimForward_Q, elimBackward_X, elimBackVar]

def universal_residual_eliminate_U : EAt K r ≃+* EFree K :=
  RingEquiv.ofRingHom (elimForward K r) (elimBackward K r) (elimToBack K r) (elimBackTo K r)

section Domain
private def freePointVar : Sum (Fin 5) Bool → K
  | .inl _ => 0
  | .inr _ => 1
private def freePoint : EFree K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (freePointVar K)
private theorem freePoint_X (j : Sum (Fin 5) Bool) :
    freePoint K (MvPolynomial.X j) = freePointVar K j := by
  simp only [freePoint, MvPolynomial.eval₂Hom_X']
private theorem freePoint_ell (j : Fin 5) : freePoint K (elimCartan K r (ell K j)) = 1 := by
  rw [ell, map_add, map_add, elimCartan_X, elimCartan_X]
  change freePoint K (freePQ K false * freePQ K true - freeB K r) + freePoint K (freeB K j) = 1
  simp only [map_sub, map_mul, freePoint_X, freePointVar, mul_one, sub_zero, add_zero]

variable [IsDomain K]

private theorem free_vProduct_ne_zero : elimCartan K r (vProduct K) ≠ 0 := by
  intro hz
  have h1 : freePoint K (elimCartan K r (vProduct K)) = 1 := by
    simp only [vProduct, headProduct, map_mul, freePoint_ell, mul_one]
  rw [hz, map_zero] at h1
  exact zero_ne_one h1

theorem universal_residual_vProduct_ne_zero : eAtCoeff K r (vProduct K) ≠ 0 := by
  intro hz
  have h := congrArg (elimForward K r) hz
  rw [elimForward_C, map_zero] at h
  exact free_vProduct_ne_zero K r h

-- Pin the standard EAt self-action for the Ore-localization elaborator.
local instance elimEAtRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)
local instance elimEAtModule : Module (EAt K r) (EAt K r) :=
  @Semiring.toModule (EAt K r) (Ideal.Quotient.semiring (pivotAtIdeal K r))
local instance elimEAtAction : DistribMulAction (EAt K r) (EAt K r) :=
  (elimEAtModule K r).toDistribMulAction

theorem universal_residual_localization_injective :
    Function.Injective (algebraMap (EAt K r) (EAtDense K r)) := by
  intro a b h
  let d := eAtCoeff K r (vProduct K)
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := EAtDense K r) d h
  apply (universal_residual_eliminate_U K r).injective
  change elimForward K r a = elimForward K r b
  have hd : elimForward K r d ≠ 0 := by
    change elimForward K r (eAtCoeff K r (vProduct K)) ≠ 0
    rw [elimForward_C]
    exact free_vProduct_ne_zero K r
  have hh : (elimForward K r d) ^ n * elimForward K r a =
      (elimForward K r d) ^ n * elimForward K r b := by
    simpa only [map_mul, map_pow] using congrArg (elimForward K r) hn
  exact mul_left_cancel₀ (pow_ne_zero n hd) hh
end Domain
end EachPivot

@[simp] theorem pivotAtIdeal_three :
    pivotAtIdeal K (3 : Fin 5) = W4Universal.pivotIdeal K := rfl

theorem residual_three_uses_original_vProduct :
    eAtCoeff K (3 : Fin 5) (vProduct K) = W4Universal.eCoeff K (vProduct K) := rfl

#print axioms universal_residual_pq
#print axioms universal_residual_eliminate_U
#print axioms universal_residual_vProduct_ne_zero
#print axioms universal_residual_localization_injective
#print axioms residual_three_uses_original_vProduct

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
