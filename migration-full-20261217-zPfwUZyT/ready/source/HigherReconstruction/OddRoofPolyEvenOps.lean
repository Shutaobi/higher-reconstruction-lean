import HigherReconstruction.OddRoofPolyEvenD
import HigherReconstruction.OddRoofPolyComm
import HigherReconstruction.OddRoofPolyContract
/-! Derivations and contractions on the same exterior coordinates.
The Euler slot is an even derivation paired with an odd contraction,
not a second exterior multiplication. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] (i j : Option I)

def dL : Poly k I →ₗ[k] Poly k I where
  toFun p s := applyCoordinate i (p s)
  map_add' p q := by funext s; exact map_add (applyCoordinate i) _ _
  map_smul' c p := by funext s; exact map_smul (applyCoordinate i) _ _

theorem d_apply (p : Poly k I) (s : Finset (Option I)) :
    dL i p s = applyCoordinate i (p s) := rfl

theorem d_comm (p : Poly k I) : dL i (dL j p) = dL j (dL i p) := by
  funext s
  exact coefficient_comm i j (p s)

theorem d_colour {d : ℤ} {p : Poly k I} (h : Colour d p) : Colour d (dL i p) := by
  intro s hs
  apply h
  intro he
  exact hs (by rw [d_apply,he,map_zero])

theorem d_sign (n : ℕ) (x : La k I) :
    applyCoordinate i ((-1 : La k I)^n*x) = (-1 : La k I)^n*applyCoordinate i x := by
  rw [sign_act k,sign_act k,map_smul]

variable (z : Labels I)

theorem d_contract (p : Poly k I) : dL i (contractL z j p) = contractL z j (dL i p) := by
  funext s
  rw [d_apply,contracted,contracted,d_apply]
  by_cases h : j ∈ s
  · rw [if_pos h,if_pos h,map_zero]
  rw [if_neg h,if_neg h,d_sign]

theorem d_wedge (p q : Poly k I) :
    dL i (wedgeL z p q) = wedgeL z (dL i p) q + wedgeL z p (dL i q) := by
  funext s
  simp only [Pi.add_apply,wedge_apply,wedge,d_apply,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [coefficient_rule,d_sign]

#print axioms dL
#print axioms d_comm
#print axioms d_colour
#print axioms d_sign
#print axioms d_contract
#print axioms d_wedge
end HigherReconstruction.OddRoof.DiscChart.Weight
