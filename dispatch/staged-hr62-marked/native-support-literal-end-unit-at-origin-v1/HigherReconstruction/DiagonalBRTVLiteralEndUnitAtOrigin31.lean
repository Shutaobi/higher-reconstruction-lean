import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Detect the literal stable identity by its diagonal entry at the
closed point. If the given literal factorization is minimal at that
point, the actual degree-minus-one boundary formula vanishes on each
matrix entry after constantCoeff. A chosen diagonal of the actual
literal identity is one. No claim of minimality of a given folded
factorization is made by this criterion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cycles cls exacts)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
private abbrev literalAtOriginTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalAtOriginTable31 F
local notation "φ" => algebraMap k (P k I)

theorem literalEndIdentity_ne_zero_of_minimal_entries31
    (i : Q.down.size.idx) (hD : ∀ a b, constantCoeff (Q.down.D a b) = 0) :
    (ℒ).ident Q ≠ 0 := by
  classical
  intro hi
  let D := (ℒ).hom Q Q
  let z : cycles D 0 := ⟨(ℒ).id Q,(ℒ).closed Q⟩
  have hz : z ∈ exacts D 0 := (Submodule.Quotient.mk_eq_zero _).mp hi
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) z.val).mp hz
  have hm := congrArg (fun a : D.X 0 => Z2.raw φ a) hw
  change Z2.raw φ (((ℒ).hom Q Q).d (-1) w) = Z2.raw φ ((ℒ).id Q) at hm
  rw [Z2.entry_d, Z2.entry_id] at hm
  let W := Z2.raw φ w
  have hd : Q.down.D * W + W * Q.down.D = 1 := by
    simpa [DiagonalWeights.twist, show (-1:ℤ) % 2 ≠ 0 by decide] using hm
  have e := congrArg (fun a : Matrix Q.down.size.idx Q.down.size.idx (P k I) =>
    constantCoeff (a i i)) hd
  simp only [Matrix.add_apply, map_add, Matrix.mul_apply, map_sum] at e
  have h₁ : (∑ j, constantCoeff (Q.down.D i j * W j i)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [map_mul,hD,zero_mul]
  have h₂ : (∑ j, constantCoeff (W i j * Q.down.D j i)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [map_mul,hD,mul_zero]
  have h₃ : constantCoeff ((1 : Matrix Q.down.size.idx Q.down.size.idx (P k I)) i i) = (1:k) := by
    simp [Matrix.one_apply]
  rw [h₁,h₂,zero_add,h₃] at e
  exact zero_ne_one e

#print axioms literalEndIdentity_ne_zero_of_minimal_entries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
