import HigherReconstruction.GQChart
import HigherReconstruction.FormalCoordinateErasure

/-!
# A two-by-two matrix factorization on the actual central surface
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Spin
open Chart FormalCoordinateErasure
open MvPowerSeries (X C constantCoeff)
universe u
variable {K : Type u} [Field K]
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)
set_option maxHeartbeats 1800000



section
variable {S : Type u} [CommRing S]

def mat (a b c d : S) : Module.End S (Fin 2 → S) where
  toFun v := ![a*v 0+b*v 1,c*v 0+d*v 1]
  map_add' x y := by
    funext j
    fin_cases j <;> simp <;> ring
  map_smul' r x := by
    funext j
    fin_cases j <;> simp <;> ring

theorem mat_first (a b c d : S) (v) : mat a b c d v 0 = a*v 0+b*v 1 := rfl

theorem mat_last (a b c d : S) (v) : mat a b c d v 1 = c*v 0+d*v 1 := rfl

theorem adjugate (a b c d : S) (v) :
    mat d (-b) (-c) a (mat a b c d v) = (a*d-b*c) • v := by
  funext j
  have h : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
  rcases h j with rfl|rfl
  · rw [Pi.smul_apply,smul_eq_mul,mat_first,mat_first,mat_last]; ring
  · rw [Pi.smul_apply,smul_eq_mul,mat_last,mat_first,mat_last]; ring

theorem adjoint (a b c d : S) (v) :
    mat a b c d (mat d (-b) (-c) a v) = (a*d-b*c) • v := by
  simpa only [neg_neg,neg_mul_neg,mul_comm d a] using adjugate d (-b) (-c) a v

end

variable (r : K)

abbrev pos : Ring3 K := χ + C r * υ^2
abbrev neg : Ring3 K := χ - C r * υ^2

theorem determinant (hr : r*r = -1) :
    pos r * neg r - (-(υ*ζ)) * ζ = Surface.surf := by
  have e : (C r : Ring3 K)^2 = -1 := by rw [pow_two,←map_mul,hr,map_neg,map_one]
  rw [pos,neg,←sq_sub_sq,mul_pow,e,Surface.surf]
  ring

def test (hr : r*r = -1) : MF (Ring3 K) Surface.surf 2 2 where
  d₀ := mat (neg r) (- (-(υ*ζ))) (-ζ) (pos r)
  d₁ := mat (pos r) (-(υ*ζ)) ζ (neg r)
  d₀₁ v := by rw [adjugate,determinant r hr]
  d₁₀ v := by rw [adjoint,determinant r hr]

#print axioms adjugate
#print axioms determinant
#print axioms test

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Spin

