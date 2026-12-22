import HROriginalKMClosedVAxisPolynomial
import HROriginalKMClosedVSpecializationRatio
import HROriginalKMPrimeDivisorIntersection

/-! Exact polynomial pairs on the middle nil coefficient node.
Its two axes agree at one constant; there is no extra independent
choice at the node. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C X)
open HigherReconstruction.HROriginalKMPrimeDivisorIntersection
universe u
variable (K : Type u) [Field K]

private theorem closedVAxisRestore_mapC (j : Bool) (a : K) :
    closedVAxisRestore K j (C a) = MvPolynomial.C a := by
  simp only [closedVAxisRestore, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem closedVAxisRestore_mapX (j : Bool) :
    closedVAxisRestore K j X = MvPolynomial.X (!j) := by
  simp only [closedVAxisRestore, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem closedVAxisRead_restore_self (j : Bool) (p : Polynomial K) :
    closedVAxisRead K j 0 (closedVAxisRestore K j p) = p := by
  have h : (closedVAxisRead K j 0).comp (closedVAxisRestore K j) = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext
    · intro a
      change closedVAxisRead K j 0 (closedVAxisRestore K j (C a)) = C a
      rw [closedVAxisRestore_mapC, closedVAxisRead_C]
    · change closedVAxisRead K j 0 (closedVAxisRestore K j X) = X
      rw [closedVAxisRestore_mapX, closedVAxisRead_other]
  exact DFunLike.congr_fun h p

private theorem closedVAxisRead_restore_cross (j : Bool) (p : Polynomial K) :
    closedVAxisRead K j 0 (closedVAxisRestore K (!j) p) = C (Polynomial.constantCoeff p) := by
  have h : (closedVAxisRead K j 0).comp (closedVAxisRestore K (!j)) =
      (C : K →+* Polynomial K).comp Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro a
      change closedVAxisRead K j 0 (closedVAxisRestore K (!j) (C a)) = C (Polynomial.constantCoeff (C a))
      rw [closedVAxisRestore_mapC, closedVAxisRead_C]
      simp
    · change closedVAxisRead K j 0 (closedVAxisRestore K (!j) X) = C (Polynomial.constantCoeff X)
      rw [closedVAxisRestore_mapX, Bool.not_not, closedVAxisRead_selected]
      simp
  exact DFunLike.congr_fun h p

private theorem closedVNode_coeff_equal (x : ClosedVPivotPoly K) :
    Polynomial.constantCoeff (closedVAxisRead K true 0 x) =
      Polynomial.constantCoeff (closedVAxisRead K false 0 x) := by
  have h : Polynomial.constantCoeff.comp (closedVAxisRead K true 0) =
      Polynomial.constantCoeff.comp (closedVAxisRead K false 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change Polynomial.constantCoeff (closedVAxisRead K true 0 (MvPolynomial.C a)) =
        Polynomial.constantCoeff (closedVAxisRead K false 0 (MvPolynomial.C a))
      rw [closedVAxisRead_C, closedVAxisRead_C]
    · intro j
      cases j
      · change Polynomial.constantCoeff (closedVAxisRead K true 0 (MvPolynomial.X (!true))) =
          Polynomial.constantCoeff (closedVAxisRead K false 0 (MvPolynomial.X false))
        rw [closedVAxisRead_other, closedVAxisRead_selected]
        simp
      · change Polynomial.constantCoeff (closedVAxisRead K true 0 (MvPolynomial.X true)) =
          Polynomial.constantCoeff (closedVAxisRead K false 0 (MvPolynomial.X (!false)))
        rw [closedVAxisRead_selected, closedVAxisRead_other]
        simp
  exact DFunLike.congr_fun h x

theorem closedVNode_polynomial_pair_lift (A B : Polynomial K)
    (h : Polynomial.constantCoeff A = Polynomial.constantCoeff B) :
    ∃ x : ClosedVPivotPoly K, closedVAxisRead K true 0 x = A ∧ closedVAxisRead K false 0 x = B := by
  refine ⟨closedVAxisRestore K true A + closedVAxisRestore K false B -
    MvPolynomial.C (Polynomial.constantCoeff A), ?_, ?_⟩
  · rw [map_sub, map_add, closedVAxisRead_restore_self, closedVAxisRead_C]
    change A + closedVAxisRead K true 0 (closedVAxisRestore K (!true) B) -
      C (Polynomial.constantCoeff A) = A
    rw [closedVAxisRead_restore_cross, ← h, add_sub_cancel_right]
  · rw [map_sub, map_add, closedVAxisRead_C]
    change closedVAxisRead K false 0 (closedVAxisRestore K (!false) A) +
      closedVAxisRead K false 0 (closedVAxisRestore K false B) - C (Polynomial.constantCoeff A) = B
    rw [closedVAxisRead_restore_cross, closedVAxisRead_restore_self, add_comm, add_sub_cancel_right]

def closedVNodePairRead : ClosedVPivotPoly K →+* Polynomial K × Polynomial K :=
  (closedVAxisRead K true 0).prod (closedVAxisRead K false 0)

theorem closedVNodePairRead_range :
    Set.range (closedVNodePairRead K) =
      {t | Polynomial.constantCoeff t.1 = Polynomial.constantCoeff t.2} := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    exact closedVNode_coeff_equal K x
  · intro h
    obtain ⟨x,hA,hB⟩ := closedVNode_polynomial_pair_lift K t.1 t.2 h
    exact ⟨x, Prod.ext hA hB⟩

theorem closedVNodePairRead_ker :
    RingHom.ker (closedVNodePairRead K) = Ideal.span {closedVp K * closedVq K} := by
  have hp : (Ideal.span {closedVp K}).IsPrime := by
    simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_zero, sub_zero] using closedVAxisIdeal_prime K false 0
  have hn : closedVq K ∉ Ideal.span {closedVp K} := by
    intro hx
    have h : closedVq K ∈ RingHom.ker (closedVAxisRead K false 0) := by
      rw [closedVAxisRead_ker]
      simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_zero, sub_zero] using hx
    exact Polynomial.X_ne_zero ((closedVAxisRead_other K false 0).symm.trans (RingHom.mem_ker.mp h))
  rw [principalPrimeDivisor_inter hp hn]
  ext x
  constructor
  · intro h
    have z := RingHom.mem_ker.mp h
    change (closedVAxisRead K true 0 x, closedVAxisRead K false 0 x) = (0,0) at z
    have hq := RingHom.mem_ker.mpr (congrArg Prod.fst z : closedVAxisRead K true 0 x = 0)
    have hp' := RingHom.mem_ker.mpr (congrArg Prod.snd z : closedVAxisRead K false 0 x = 0)
    rw [closedVAxisRead_ker] at hp' hq
    exact ⟨by simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_zero, sub_zero] using hp',
      by simpa only [closedVAxisIdeal, closedVAxisMark, closedVq, map_zero, sub_zero] using hq⟩
  · intro h
    have hp' : x ∈ RingHom.ker (closedVAxisRead K false 0) := by
      rw [closedVAxisRead_ker]
      simpa only [closedVAxisIdeal, closedVAxisMark, closedVp, map_zero, sub_zero] using h.1
    have hq : x ∈ RingHom.ker (closedVAxisRead K true 0) := by
      rw [closedVAxisRead_ker]
      simpa only [closedVAxisIdeal, closedVAxisMark, closedVq, map_zero, sub_zero] using h.2
    exact RingHom.mem_ker.mpr (Prod.ext (RingHom.mem_ker.mp hq) (RingHom.mem_ker.mp hp'))

#print axioms closedVNode_polynomial_pair_lift
#print axioms closedVNodePairRead_range
#print axioms closedVNodePairRead_ker
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
