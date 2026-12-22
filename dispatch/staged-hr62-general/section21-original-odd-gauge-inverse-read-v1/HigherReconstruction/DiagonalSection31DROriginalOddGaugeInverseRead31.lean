import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGauge31
import HigherReconstruction.OddRoofGaugeUnit

/-! Read the inverse of the literal adjusted gauge on its finite local
geometric cut.  Thus this same inverse preserves the native submodules
already stable under its deviation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Gauge

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddExpandedGaugeInv_geometric31 (q : ℕ) (x : W P)
    (hx : ((deviation f)^(q+1)) x = 0) :
    (actualOddExpandedGaugeIso31 P f hf).symm x =
      geometric (-(deviation f)) (q+1) x := by
  let g := actualOddExpandedGaugeIso31 P f hf
  let N : Module.End k (W P) := deviation f
  let L : Module.End k (W P) := -N
  have hp : L^(q+1) = (-1:k)^(q+1) • N^(q+1) := by
    rw [← smul_pow]
    simp [L]
  have hN : (N^(q+1)) x = 0 := hx
  have hL : (L^(q+1)) x = 0 := by
    rw [hp,LinearMap.smul_apply,hN,smul_zero]
  have he : (1-L : Module.End k (W P)) = expand f := by
    change 1 - (-(expand f - 1)) = expand f
    abel
  change g.symm x = geometric L (q+1) x
  apply g.injective
  rw [g.apply_symm_apply]
  change x = expand f (geometric L (q+1) x)
  rw [← he, ← Module.End.mul_apply,geom_left]
  change x = x - (L^(q+1)) x
  rw [hL,sub_zero]

theorem actualOddExpandedGaugeInv_mem31 (S : Submodule k (W P))
    (stable : ∀ {z : W P}, z ∈ S → deviation f z ∈ S) {x : W P} (hx : x ∈ S) :
    (actualOddExpandedGaugeIso31 P f hf).symm x ∈ S := by
  let L : Module.End k (W P) := -(deviation f)
  obtain ⟨q,hq⟩ := nilpotence P hf x
  have hstep : ∀ {z : W P}, z ∈ S → L z ∈ S := by
    intro z hz
    change -(deviation f z) ∈ S
    exact S.neg_mem (stable hz)
  have covered (n : ℕ) : geometric L n x ∈ S := by
    induction n with
    | zero =>
      change (0 : W P) ∈ S
      exact S.zero_mem
    | succ n ih =>
      change geometric L n x + (L^n) x ∈ S
      exact S.add_mem ih (power_stable hstep hx n)
  rw [actualOddExpandedGaugeInv_geometric31 P f hf q x (hq _ (Nat.lt_succ_self q))]
  exact covered (q+1)

theorem actualOddRelativeGauge_dev_read31 (x : W P) :
    ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) x =
      (actualOddExpandedGaugeIso31 P f hf).symm
        (actualOddPeriodFlip31 P (deviation f (actualOddPeriodFlip31 P x)) - deviation f x) := by
  let g := actualOddExpandedGaugeIso31 P f hf
  let s := actualOddPeriodFlip31 P
  have hss : s (s x) = x :=
    HigherReconstruction.Characteristic.Unfold.Smith.twice (chargeQ : E P → ℤ) x
  have hD (z : W P) : deviation f z = g z - z := rfl
  have hd : s (g (s x)) - g x = s (deviation f (s x)) - deviation f x := by
    simp only [hD,map_sub,hss]
    abel
  change g.symm (s (g (s x))) - x =
    g.symm (s (deviation f (s x)) - deviation f x)
  calc
    _ = g.symm (s (g (s x))) - g.symm (g x) :=
      congrArg (fun z : W P => g.symm (s (g (s x))) - z) (g.symm_apply_apply x).symm
    _ = g.symm (s (g (s x)) - g x) := (map_sub g.symm _ _).symm
    _ = _ := congrArg g.symm hd

#print axioms actualOddExpandedGaugeInv_geometric31
#print axioms actualOddExpandedGaugeInv_mem31
#print axioms actualOddRelativeGauge_dev_read31
end HigherReconstruction.OddRoof.Taylor.Prism
end
