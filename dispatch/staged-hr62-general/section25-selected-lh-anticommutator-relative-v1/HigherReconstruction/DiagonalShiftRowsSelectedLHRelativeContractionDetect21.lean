import HigherReconstruction.BarMarked

/-! The tensor computation for the normalized bar homotopy. Use the
fixed right projector and the explicit left parity, not two equal
flanks. The equality of the two bar maps is then detected by their
actual cogenerators. -/
noncomputable section
namespace HigherReconstruction.BarMarked
open BarTriangular BarCoderivation
open scoped TensorProduct

variable {k A : Type*} [Field k]
local notation "W" => Words k A
local notation "EndW" => W →ₗ[k] W

private theorem selectedTensor_add_left21 (L M R : EndW) :
    TensorProduct.map (L+M) R = TensorProduct.map L R + TensorProduct.map M R := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.add_tmul]

private theorem selectedTensor_add_right21 (L M R : EndW) :
    TensorProduct.map L (M+R) = TensorProduct.map L M + TensorProduct.map L R := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.tmul_add]

private theorem selectedTensor_neg_left21 (L R : EndW) :
    TensorProduct.map (-L) R = -TensorProduct.map L R := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul, LinearMap.neg_apply, TensorProduct.neg_tmul]

theorem selectedBarAnticommutatorRelative21 {B H K s : EndW}
    (hb : Relative LinearMap.id s B) (hh : Relative K s H)
    (ss : s.comp s = LinearMap.id)
    (sB : s.comp B = -(B.comp s)) (sH : s.comp H = -(H.comp s))
    (bK : B.comp K = K.comp B) :
    Relative K LinearMap.id (B.comp H + H.comp B) := by
  let U := TensorProduct.map B (LinearMap.id : EndW) + TensorProduct.map s B
  let V := TensorProduct.map H K + TensorProduct.map s H
  have hB : deconcat.comp B = U.comp deconcat := hb
  have hH : deconcat.comp H = V.comp deconcat := hh
  have t : U.comp V + V.comp U =
      TensorProduct.map (B.comp H + H.comp B) K +
      TensorProduct.map (LinearMap.id : EndW) (B.comp H + H.comp B) := by
    unfold U V
    simp only [LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, ss, sB, sH, bK,
      selectedTensor_add_left21, selectedTensor_add_right21, selectedTensor_neg_left21]
    abel
  have bh : deconcat.comp (B.comp H) = (U.comp V).comp deconcat := by
    rw [← LinearMap.comp_assoc, hB, LinearMap.comp_assoc, hH, ← LinearMap.comp_assoc]
  have h_b : deconcat.comp (H.comp B) = (V.comp U).comp deconcat := by
    rw [← LinearMap.comp_assoc, hH, LinearMap.comp_assoc, hB, ← LinearMap.comp_assoc]
  change deconcat.comp (B.comp H + H.comp B) =
    (TensorProduct.map (B.comp H + H.comp B) K +
      TensorProduct.map LinearMap.id (B.comp H + H.comp B)).comp deconcat
  rw [LinearMap.comp_add, bh, h_b, ← LinearMap.add_comp, t]

theorem selectedBarProjectorDifferenceRelative21 {K : EndW} (h : Coal K) :
    Relative K LinearMap.id (K - LinearMap.id) := by
  have sL : TensorProduct.map (K - LinearMap.id) K =
      TensorProduct.map K K - TensorProduct.map LinearMap.id K := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, TensorProduct.sub_tmul]
  have sR : TensorProduct.map LinearMap.id (K - LinearMap.id) =
      TensorProduct.map LinearMap.id K - TensorProduct.map (LinearMap.id : EndW) LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, TensorProduct.tmul_sub]
  unfold Coal at h
  unfold Relative
  rw [LinearMap.comp_sub, LinearMap.comp_id, h, sL, sR]
  simp only [LinearMap.sub_comp, LinearMap.add_comp, TensorProduct.map_id, LinearMap.id_comp]
  abel

theorem selectedBarContraction_of_core21 {B H K s : EndW}
    (hb : Relative LinearMap.id s B) (hh : Relative K s H)
    (ss : s.comp s = LinearMap.id)
    (sB : s.comp B = -(B.comp s)) (sH : s.comp H = -(H.comp s))
    (bK : B.comp K = K.comp B) (Kc : Coal K) (K0 : K 1 = 1)
    (core : corestrict.comp (B.comp H + H.comp B) =
      corestrict.comp (K - LinearMap.id)) :
    B.comp H + H.comp B = K - LinearMap.id :=
  Relative.ext (selectedBarAnticommutatorRelative21 hb hh ss sB sH bK)
    (selectedBarProjectorDifferenceRelative21 Kc) K0 rfl core

#print axioms selectedBarAnticommutatorRelative21
#print axioms selectedBarProjectorDifferenceRelative21
#print axioms selectedBarContraction_of_core21
end HigherReconstruction.BarMarked
end
