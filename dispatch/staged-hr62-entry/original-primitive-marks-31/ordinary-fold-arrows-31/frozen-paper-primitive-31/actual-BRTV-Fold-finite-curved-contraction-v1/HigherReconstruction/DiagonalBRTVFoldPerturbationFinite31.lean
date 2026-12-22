import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31
import Mathlib.Tactic.NoncommRing

/-! Constructive finite correction of a near-contraction of a curved
operator. A scalar square suffices: the defect commutes with the
differential, and a nilpotent defect is removed by a finite sum. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
universe u v
variable {R : Type u} [CommRing R]

def foldFiniteCorrection31 {E : Type v} [Ring E] (N : E) : ℕ → E
  | 0 => 0
  | m+1 => foldFiniteCorrection31 N m + (-N)^m

theorem foldFiniteCorrection_telescopes31 {E : Type v} [Ring E] (N : E) (m : ℕ) :
    (1+N) * foldFiniteCorrection31 N m = 1 - (-N)^m := by
  induction m with
  | zero => simp [foldFiniteCorrection31]
  | succ m hm =>
      rw [foldFiniteCorrection31, mul_add, hm, add_mul, one_mul, pow_succ', neg_mul]
      abel

theorem foldFiniteCorrection_commutes31 {E : Type v} [Ring E] {D N : E}
    (hN : Commute D N) (m : ℕ) :
    Commute D (foldFiniteCorrection31 N m) := by
  have hneg : Commute D (-N) := by
    change D * (-N) = (-N) * D
    rw [mul_neg,neg_mul,hN.eq]
  induction m with
  | zero => exact Commute.zero_right D
  | succ m hm =>
      change D * (foldFiniteCorrection31 N m + (-N)^m) =
        (foldFiniteCorrection31 N m + (-N)^m) * D
      rw [mul_add,add_mul,hm.eq,(hneg.pow_right m).eq]

theorem foldCurvedDefect_commutes31 {M : Type v} [AddCommGroup M] [Module R M]
    (F : R) (D H : Module.End R M) (hD : D*D=F • (1 : Module.End R M)) :
    Commute D (D*H+H*D-1) := by
  have h : D*(D*H+H*D) = (D*H+H*D)*D := calc
    D*(D*H+H*D) = (D*D)*H+D*H*D := by noncomm_ring
    _ = F • H + D*H*D := by rw [hD,smul_mul_assoc,one_mul]
    _ = D*H*D + F • H := add_comm _ _
    _ = D*H*D + H*(D*D) := by rw [hD,mul_smul_comm,mul_one]
    _ = (D*H+H*D)*D := by noncomm_ring
  change D*(D*H+H*D-1) = (D*H+H*D-1)*D
  rw [mul_sub,sub_mul,mul_one,one_mul,h]

theorem foldCurvedContraction_of_nilpotent_defect31 {M : Type v} [AddCommGroup M] [Module R M]
    (F : R) (D H : Module.End R M) (hD : D*D=F • (1 : Module.End R M))
    (m : ℕ) (hm : (-(D*H+H*D-1))^m=0) :
    ∃ G : Module.End R M, D*G+G*D=1 := by
  let N := D*H+H*D-1
  let S := foldFiniteCorrection31 N m
  have hDS : D*S=S*D :=
    (foldFiniteCorrection_commutes31 (foldCurvedDefect_commutes31 F D H hD) m).eq
  have hS : (1+N)*S=1 := by
    rw [show (1+N)*S=1-(-N)^m from foldFiniteCorrection_telescopes31 N m,hm,sub_zero]
  have hN : D*H+H*D=1+N := by dsimp only [N]; abel
  refine ⟨H*S,?_⟩
  rw [← mul_assoc D H S,mul_assoc H S D,← hDS,← mul_assoc H D S,← add_mul,hN,hS]

#print axioms foldFiniteCorrection_telescopes31
#print axioms foldFiniteCorrection_commutes31
#print axioms foldCurvedDefect_commutes31
#print axioms foldCurvedContraction_of_nilpotent_defect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
