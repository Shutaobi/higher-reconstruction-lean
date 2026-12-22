import HigherReconstruction.DiagonalBRTVCWFreeLineBarRightEval31

/-! Positive-arity contraction of the actual normalized Chen--Wang
coface on the genuine free-line source, with any actual Ω-stage as
target. The opposing signs cancel on the same concrete merged word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open scoped BigOperators
open FreeLineContraction31 (freeLine)
open GenericRaw (RowAt pack eps)
open GenericTensorDescend (coface ext_packed)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable {N : Coh R}
local notation "L" => freeLine R

private theorem eps_sq31 (p : ℕ) : eps k p * eps k p = 1 := by
  induction p with
  | zero => rw [GenericRaw.eps_zero, one_mul]
  | succ p ih => rw [GenericRaw.eps_succ, neg_mul_neg, ih]

private theorem cancel_right_faces31 {V : Type u} [AddCommGroup V] [Module k V]
    (p : ℕ) (F S J y : V) :
    eps k p • (-F+S+eps k p • J) +
      eps k (p+1) • (-F+(S+eps k p • J)+eps k (p+1) • y) = y := by
  let z : V := -F+S+eps k p • J
  rw [← add_assoc (-F) S (eps k p • J)]
  change eps k p • z + eps k (p+1) • (z + eps k (p+1) • y) = y
  rw [smul_add (eps k (p+1)) z (eps k (p+1) • y), smul_smul,
    eps_sq31, one_smul, GenericRaw.eps_succ, neg_smul]
  abel

theorem coface_contract_identity31 (p t : ℕ) (g : RowAt k L N (p+1) t) :
    coface k R L (N:=N) p t (rightContract31 k R p t g) +
      rightContract31 k R (p+1) t (coface k R L (N:=N) (p+1) t g) = g := by
  apply ext_packed k R L (stage k N t) (p+1)
  intro w x
  rw [LinearMap.add_apply, coface_contract_pack31, contract_coface_pack31]
  exact cancel_right_faces31 k p _ _ _ _

theorem coface_positive_closed_primitive31 (p t : ℕ) (g : RowAt k L N (p+1) t)
    (hg : coface k R L (N:=N) (p+1) t g = 0) :
    coface k R L (N:=N) p t (rightContract31 k R p t g) = g := by
  have h := coface_contract_identity31 k R p t g
  have hz : rightContract31 k R (p+1) t (0 : RowAt k L N ((p+1)+1) t) = 0 := by
    apply LinearMap.ext
    intro x
    simp only [rightContract31, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, smul_zero]
  rw [hg, hz, add_zero] at h
  exact h

#print axioms coface_contract_identity31
#print axioms coface_positive_closed_primitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
