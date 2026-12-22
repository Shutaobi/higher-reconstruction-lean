import D5GeoKMW4UniversalRatioGeneration

/-! Eliminate the old U using U=p₄q₄−b₄ on the actual universal
E4 presentation. The localization injection here concerns E4 only;
it does not assume or prove identification with the old dense graph. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [CommRing K]

abbrev E4Free := MvPolynomial (Sum (Fin 5) Bool) K
private abbrev freeB (j : Fin 5) : E4Free K := MvPolynomial.X (Sum.inl j)
private abbrev freePQ (j : Bool) : E4Free K := MvPolynomial.X (Sum.inr j)
private def elimCartanVar : Option (Fin 5) → E4Free K
  | none => freePQ K false * freePQ K true - freeB K 3
  | some j => freeB K j
private def elimCartan : Cartan K →+* E4Free K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (elimCartanVar K)
private theorem elimCartan_C (a : K) :
    elimCartan K (MvPolynomial.C a) = MvPolynomial.C a := by
  simp only [elimCartan, MvPolynomial.eval₂Hom_C]
private theorem elimCartan_X (j : Option (Fin 5)) :
    elimCartan K (MvPolynomial.X j) = elimCartanVar K j := by
  simp only [elimCartan, MvPolynomial.eval₂Hom_X']
private theorem elimCartan_l4 : elimCartan K (ell K 3) = freePQ K false * freePQ K true := by
  simp only [ell, map_add, elimCartan_X, elimCartanVar, sub_add_cancel]

private def elimRaw : PivotPoly K →+* E4Free K :=
  MvPolynomial.eval₂Hom (elimCartan K) (freePQ K)
private theorem elimRaw_C (a : Cartan K) :
    elimRaw K (MvPolynomial.C a) = elimCartan K a := by
  simp only [elimRaw, MvPolynomial.eval₂Hom_C]
private theorem elimRaw_X (j : Bool) :
    elimRaw K (MvPolynomial.X j) = freePQ K j := by
  simp only [elimRaw, MvPolynomial.eval₂Hom_X']
private theorem elimRaw_kills : pivotIdeal K ≤ RingHom.ker (elimRaw K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K 3) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [(elimRaw K).map_sub, (elimRaw K).map_mul, elimRaw_X, elimRaw_C, elimCartan_l4, sub_self]

private def elimForward : E4 K →+* E4Free K :=
  Ideal.Quotient.lift (pivotIdeal K) (elimRaw K)
    (fun _ h => RingHom.mem_ker.mp (elimRaw_kills K h))
private theorem elimForward_C (a : Cartan K) :
    elimForward K (eCoeff K a) = elimCartan K a := by
  simpa only [elimForward, eCoeff, RingHom.comp_apply, eMk, Ideal.Quotient.lift_mk] using elimRaw_C K a
private theorem elimForward_P : elimForward K (p4 K) = freePQ K false := by
  simpa only [elimForward, p4, eMk, Ideal.Quotient.lift_mk] using elimRaw_X K false
private theorem elimForward_Q : elimForward K (q4 K) = freePQ K true := by
  simpa only [elimForward, q4, eMk, Ideal.Quotient.lift_mk] using elimRaw_X K true

private def elimBackVar : Sum (Fin 5) Bool → E4 K
  | .inl j => eCoeff K (MvPolynomial.X (some j))
  | .inr false => p4 K
  | .inr true => q4 K
private def elimBackward : E4Free K →+* E4 K :=
  MvPolynomial.eval₂Hom ((eCoeff K).comp MvPolynomial.C) (elimBackVar K)
private theorem elimBackward_C (a : K) :
    elimBackward K (MvPolynomial.C a) = eCoeff K (MvPolynomial.C a) := by
  simp only [elimBackward, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
private theorem elimBackward_X (j : Sum (Fin 5) Bool) :
    elimBackward K (MvPolynomial.X j) = elimBackVar K j := by
  simp only [elimBackward, MvPolynomial.eval₂Hom_X']

private theorem elimBackward_cartan (a : Cartan K) :
    elimBackward K (elimCartan K a) = eCoeff K a := by
  have hh : (elimBackward K).comp (elimCartan K) = eCoeff K := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change elimBackward K (elimCartan K (MvPolynomial.C r)) = eCoeff K (MvPolynomial.C r)
      rw [elimCartan_C, elimBackward_C]
    · intro j
      cases j with
      | none =>
        change elimBackward K (elimCartan K (MvPolynomial.X none)) = eCoeff K (MvPolynomial.X none)
        rw [elimCartan_X]
        change elimBackward K (freePQ K false * freePQ K true - freeB K 3) =
          eCoeff K (MvPolynomial.X none)
        simp only [(elimBackward K).map_sub, (elimBackward K).map_mul, elimBackward_X, elimBackVar]
        rw [universal_w4_pq K]
        change eCoeff K (MvPolynomial.X none + MvPolynomial.X (some (3 : Fin 5))) -
          eCoeff K (MvPolynomial.X (some (3 : Fin 5))) = _
        rw [(eCoeff K).map_add, add_sub_cancel_right]
      | some j =>
        change elimBackward K (elimCartan K (MvPolynomial.X (some j))) = eCoeff K (MvPolynomial.X (some j))
        simp only [elimCartan_X, elimCartanVar, elimBackward_X, elimBackVar]
  exact congrArg (fun f : Cartan K →+* E4 K => f a) hh

private theorem elimToBack : (elimForward K).comp (elimBackward K) = RingHom.id (E4Free K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change elimForward K (elimBackward K (MvPolynomial.C a)) = MvPolynomial.C a
    rw [elimBackward_C, elimForward_C, elimCartan_C]
  · intro j
    cases j with
    | inl j =>
      change elimForward K (elimBackward K (MvPolynomial.X (Sum.inl j))) = freeB K j
      simp only [elimBackward_X, elimBackVar, elimForward_C, elimCartan_X, elimCartanVar]
    | inr j =>
      cases j
      · change elimForward K (elimBackward K (MvPolynomial.X (Sum.inr false))) = freePQ K false
        simp only [elimBackward_X, elimBackVar, elimForward_P]
      · change elimForward K (elimBackward K (MvPolynomial.X (Sum.inr true))) = freePQ K true
        simp only [elimBackward_X, elimBackVar, elimForward_Q]
private theorem elimBackTo : (elimBackward K).comp (elimForward K) = RingHom.id (E4 K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change elimBackward K (elimForward K (eCoeff K a)) = eCoeff K a
    rw [elimForward_C, elimBackward_cartan]
  · intro j
    cases j
    · change elimBackward K (elimForward K (p4 K)) = p4 K
      simp only [elimForward_P, elimBackward_X, elimBackVar]
    · change elimBackward K (elimForward K (q4 K)) = q4 K
      simp only [elimForward_Q, elimBackward_X, elimBackVar]

def universal_w4_eliminate_U : E4 K ≃+* E4Free K :=
  RingEquiv.ofRingHom (elimForward K) (elimBackward K) (elimToBack K) (elimBackTo K)

section Domain
variable [IsDomain K]
private def freePointVar : Sum (Fin 5) Bool → K
  | .inl _ => 0
  | .inr _ => 1
private def freePoint : E4Free K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (freePointVar K)
omit [IsDomain K] in
private theorem freePoint_X (j : Sum (Fin 5) Bool) :
    freePoint K (MvPolynomial.X j) = freePointVar K j := by
  simp only [freePoint, MvPolynomial.eval₂Hom_X']
private theorem freePoint_ell (j : Fin 5) : freePoint K (elimCartan K (ell K j)) = 1 := by
  rw [ell, map_add, map_add, elimCartan_X, elimCartan_X]
  change freePoint K (freePQ K false * freePQ K true - freeB K 3) + freePoint K (freeB K j) = 1
  simp only [map_sub, map_mul, freePoint_X, freePointVar, mul_one, sub_zero, add_zero]
private theorem free_vProduct_ne_zero : elimCartan K (vProduct K) ≠ 0 := by
  intro hz
  have h1 : freePoint K (elimCartan K (vProduct K)) = 1 := by
    simp only [vProduct, headProduct, map_mul, freePoint_ell, mul_one]
  rw [hz, map_zero] at h1
  exact zero_ne_one h1

theorem universal_w4_vProduct_ne_zero : eCoeff K (vProduct K) ≠ 0 := by
  intro hz
  have h := congrArg (elimForward K) hz
  rw [elimForward_C, map_zero] at h
  exact free_vProduct_ne_zero K h

-- Pin the standard E4 self-action for the Ore-localization elaborator.
local instance elimE4Ring : CommRing (E4 K) := Ideal.Quotient.commRing (pivotIdeal K)
local instance elimE4Module : Module (E4 K) (E4 K) :=
  @Semiring.toModule (E4 K) (Ideal.Quotient.semiring (pivotIdeal K))
local instance elimE4Action : DistribMulAction (E4 K) (E4 K) :=
  (elimE4Module K).toDistribMulAction

theorem universal_w4_localization_injective :
    Function.Injective (algebraMap (E4 K) (E4Dense K)) := by
  intro a b h
  let d := eCoeff K (vProduct K)
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := E4Dense K) d h
  apply (universal_w4_eliminate_U K).injective
  change elimForward K a = elimForward K b
  have hd : elimForward K d ≠ 0 := by
    change elimForward K (eCoeff K (vProduct K)) ≠ 0
    rw [elimForward_C]
    exact free_vProduct_ne_zero K
  have hh : (elimForward K d) ^ n * elimForward K a =
      (elimForward K d) ^ n * elimForward K b := by
    simpa only [map_mul, map_pow] using congrArg (elimForward K) hn
  exact mul_left_cancel₀ (pow_ne_zero n hd) hh
end Domain

#print axioms universal_w4_eliminate_U
#print axioms universal_w4_vProduct_ne_zero
#print axioms universal_w4_localization_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
