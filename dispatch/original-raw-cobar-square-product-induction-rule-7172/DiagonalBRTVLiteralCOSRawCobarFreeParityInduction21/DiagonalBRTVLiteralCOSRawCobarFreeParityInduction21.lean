import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDifferentialParity21

/-! Extend the actual generator anticommutation to the original free
algebra. This gives the ordinary product rule for the composite d²,
without requiring it to vanish on any generator or in the quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (m : Ops k (Sigma J))

local notation "RawV" => RawBlockAlgebra21 k J
local notation "d₀" => (rawCobDifferential21 m)
local notation "σ₀" => (rawCobParity21 k J)

theorem rawCobDifferential_one21 : d₀ (1 : RawV) = 0 := by
  have h := rawCobDifferential_leibniz21 m (1 : RawV) 1
  simp only [one_mul,map_one,mul_one] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem rawCobDifferential_scalar21 (a : k) : d₀ (algebraMap k RawV a) = 0 := by
  have e : a • (1 : RawV) = algebraMap k RawV a := by rw [Algebra.smul_def,mul_one]
  rw [← e,map_smul,rawCobDifferential_one21,smul_zero]

theorem rawCobParity_anticommuteSum21 (hm : ContactDescent.Small.Minimal (susp J) m) (x : RawV) :
    σ₀ (d₀ x) + d₀ (σ₀ x) = 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 a =>
    rw [rawCobDifferential_scalar21,map_zero,AlgHom.commutes,rawCobDifferential_scalar21,zero_add]
  | grade1 b =>
    change σ₀ (d₀ (bareBlock21 k b)) + d₀ (σ₀ (bareBlock21 k b)) = 0
    rw [rawCobParity_anticommuteBlock21 hm,neg_add_cancel]
  | mul x y hx hy =>
    have hx₁ := rawCobDifferential_leibniz21 m x y
    have hy₁ := rawCobDifferential_leibniz21 m (σ₀ x) (σ₀ y)
    have e : σ₀ (d₀ (x*y)) + d₀ (σ₀ (x*y)) =
        (σ₀ (d₀ x) + d₀ (σ₀ x)) * σ₀ y +
          σ₀ (σ₀ x) * (σ₀ (d₀ y) + d₀ (σ₀ y)) := by
      simp only [hx₁,map_add,map_mul,hy₁,add_mul,mul_add]
      abel
    rw [e,hx,hy,zero_mul,mul_zero,add_zero]
  | add x y hx hy =>
    have e : σ₀ (d₀ (x+y)) + d₀ (σ₀ (x+y)) =
        (σ₀ (d₀ x) + d₀ (σ₀ x)) + (σ₀ (d₀ y) + d₀ (σ₀ y)) := by
      simp only [map_add]
      abel
    rw [e,hx,hy,zero_add]

theorem rawCobDifferential_square_leibniz21
    (hm : ContactDescent.Small.Minimal (susp J) m) (x y : RawV) :
    d₀ (d₀ (x*y)) = d₀ (d₀ x) * y + x * d₀ (d₀ y) := by
  have hσ : σ₀ (σ₀ x) = x :=
    congrArg (fun f : RawV →ₐ[k] RawV => f x) (rawCobParity_comp_self21 (k:=k) (J:=J))
  calc
    _ = d₀ (d₀ x*y) + d₀ (σ₀ x*d₀ y) := by
      rw [rawCobDifferential_leibniz21 m x y,map_add]
    _ = d₀ (d₀ x) * y + (σ₀ (d₀ x) + d₀ (σ₀ x)) * d₀ y + x * d₀ (d₀ y) := by
      rw [rawCobDifferential_leibniz21 m (d₀ x) y,
        rawCobDifferential_leibniz21 m (σ₀ x) (d₀ y),hσ,add_mul]
      abel
    _ = _ := by rw [rawCobParity_anticommuteSum21 m hm,zero_mul,add_zero]

#print axioms rawCobDifferential_one21
#print axioms rawCobDifferential_scalar21
#print axioms rawCobParity_anticommuteSum21
#print axioms rawCobDifferential_square_leibniz21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
