import HROriginalKMD5CentralThreeCoordinateMaps
import HROriginalKMActualD5CentralEquation

/-! The genuine t=0 formal ambient is the three-variable formal ring.
The kernel of the projection is proved by division by the *original*
t; the isomorphism reads back the explicit coordinate cut on
every representative, not merely the three coordinate generators. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

theorem d5centralTimeIdeal_eq_kernel :
    originalD5TimeIdeal K = RingHom.ker (d5centralCut K) := by
  apply le_antisymm
  · rw [originalD5TimeIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact d5centralCut_X K V.t
  · intro f hf
    have hcut : d5centralCut K f = 0 := RingHom.mem_ker.mp hf
    have hdrop : Local.drop V.t f = 0 := by
      rw [← d5centralRestore_cut K f, hcut, map_zero]
    have hdiv := Local.divide V.t f
    rw [hdrop, sub_zero] at hdiv
    exact Ideal.mem_span_singleton.mpr hdiv

def originalD5CentralAmbientThreeEquiv :
    (S K ⧸ originalD5TimeIdeal K) ≃+* Chart.Ring3 K :=
  (Ideal.quotEquivOfEq (d5centralTimeIdeal_eq_kernel K)).trans
    (RingHom.quotientKerEquivOfRightInverse
      (f := (d5centralCut K).toRingHom) (g := d5centralRestore K) (d5centralCut_restore K))

private theorem d5centralQuotEquivOfEq_read {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (f : R) :
    Ideal.quotEquivOfEq h (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J f := by
  cases h
  rfl

theorem originalD5CentralAmbientThreeEquiv_read (f : S K) :
    originalD5CentralAmbientThreeEquiv K (Ideal.Quotient.mk (originalD5TimeIdeal K) f) =
      d5centralCut K f := by
  calc
    _ = RingHom.quotientKerEquivOfRightInverse
        (f := (d5centralCut K).toRingHom) (g := d5centralRestore K) (d5centralCut_restore K)
        (Ideal.Quotient.mk (RingHom.ker (d5centralCut K)) f) := by
      unfold originalD5CentralAmbientThreeEquiv
      rw [RingEquiv.trans_apply, d5centralQuotEquivOfEq_read]
      rfl
    _ = _ := RingHom.kerLift_mk (d5centralCut K).toRingHom f

#print axioms d5centralTimeIdeal_eq_kernel
#print axioms originalD5CentralAmbientThreeEquiv
#print axioms originalD5CentralAmbientThreeEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
