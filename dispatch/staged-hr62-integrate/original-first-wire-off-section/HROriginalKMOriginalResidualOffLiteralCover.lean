import HROriginalKMOriginalResidualOffWireZero
import HROriginalKMOriginalResidualOffSelect
import HROriginalKMOriginalWireOffRootCollision

/-! The actual old v branch over a literal dy/dz-open is covered
by the two extrema X′/Y′ and the five other-factor opens. Agreement
of the two points over the actual wire, not flatness or a new rank
assumption, transports the same old ordered roots across the arc. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalResidualOffLiteralCover
open W4Universal UniversalResidual UniversalResidual.HROriginalResidualOffSelect
open UniversalResidual.HROriginalResidualOffSection
open HROriginalResidualOffWireReads HROriginalResidualOffWireZero
open HROriginalWireOffArcReads HROriginalWireOffRootCollision HROriginalKMOriginalWireArcEquation
universe u
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem residualOffLiteralCover_at_same_wire
    (P : PrimeSpectrum (OldVChart K)) (Q : PrimeSpectrum (Surface c))
    (hm : ∀ a : HROriginalWireBase.Surface K, residualWireRead K a ∈ P.asIdeal ↔
      wireToAffineArc c i hi a ∈ Q.asIdeal)
    (ho : offSectionDy c ∉ Q.asIdeal ∨ offSectionDz c ∉ Q.asIdeal) :
    oldVX K ∉ P.asIdeal ∨ oldVY K ∉ P.asIdeal ∨ ∃ r : Fin 5, offPivotOtherDen K r ∉ P.asIdeal := by
  by_contra hn
  push_neg at hn
  have hden (r : Fin 5) : (RingHom.id (OldVChart K)) (offPivotOtherDen K r) ∈ P.asIdeal := hn.2.2 r
  obtain ⟨j, k, hjk, hj, hk⟩ := residual_two_factors_if_no_other_open K P (RingHom.id _) hden
  let r := fun l : Fin 5 => oldVCoeff K (MvPolynomial.X (some l))
  have hell (l : Fin 5) : oldVCoeff K (ell K l) = originalOldVU K + r l := by
    rw [ell, map_add]
    rfl
  have hdiffV : residualWireRead K (originalWireRootMark K j - originalWireRootMark K k) ∈ P.asIdeal := by
    have h := P.asIdeal.sub_mem hj hk
    change oldVCoeff K (ell K j) - oldVCoeff K (ell K k) ∈ P.asIdeal at h
    rw [hell, hell] at h
    have he : (originalOldVU K + r j) - (originalOldVU K + r k) = r j - r k := by ring
    rw [he] at h
    rw [map_sub, residualWire_root_read, residualWire_root_read]
    exact h
  have hdiffArc := (hm (originalWireRootMark K j - originalWireRootMark K k)).mp hdiffV
  rw [map_sub, affineWire_root_mark_read, affineWire_root_mark_read] at hdiffArc
  have hro := affineRootCollision_all_roots c Q j k hjk hdiffArc
  have hrv (l : Fin 5) : r l ∈ P.asIdeal := by
    have hq : wireToAffineArc c i hi (originalWireRootMark K l) ∈ Q.asIdeal := by
      rw [affineWire_root_mark_read]
      exact hro l
    have hp := (hm (originalWireRootMark K l)).mpr hq
    rwa [residualWire_root_read] at hp
  have hU : originalOldVU K ∈ P.asIdeal := by
    have hj' : originalOldVU K + r j ∈ P.asIdeal := by
      change oldVCoeff K (ell K j) ∈ P.asIdeal at hj
      rwa [hell] at hj
    simpa only [add_sub_cancel_right] using P.asIdeal.sub_mem hj' (hrv j)
  obtain ⟨hZ, hY⟩ := residual_zero_reads_wire K P hn.1 hn.2.1 hU hrv
  have hz := (hm (originalWireZMark K)).mp hZ
  have hy := (hm (originalWireYMark K)).mp hY
  rw [affineWire_Z_mark_read] at hz
  rw [affineWire_Y_mark_read] at hy
  rcases ho with hd | hd
  · apply hd
    rw [arcWire_dy_reads, pow_two]
    exact Q.asIdeal.neg_mem (Q.asIdeal.add_mem hz (Q.asIdeal.mul_mem_right _ (hro 0)))
  · apply hd
    rw [arcWire_dz_reads]
    exact Q.asIdeal.neg_mem (Q.asIdeal.add_mem hy
      (Q.asIdeal.mul_mem_right _ (Q.asIdeal.mul_mem_right _ (hro 2))))

#print axioms residualOffLiteralCover_at_same_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalResidualOffLiteralCover
