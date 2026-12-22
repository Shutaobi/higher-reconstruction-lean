import HigherReconstruction.OddRoofCFTau
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} {A B : ℤ}


omit [Fintype I] in
theorem dual_colour (o : Labels I) (c : Option I) (hx : Colour (p+1) X) :
    Colour (p+eps c) (dual o c X) := by
  cases c with
  | some i => exact Weight.d_colour (some i) hx
  | none =>
    intro s hs
    have h := Weight.contraction_colour o hx none s hs
    rw [eps]
    omega

omit [Fintype I] in
theorem coord_colour (o : Labels I) (c : Option I) (hx : Colour (p+1) X) :
    Colour (p+1-eps c) (coord o c X) := by
  cases c with
  | some i => exact Weight.contract_colour o (some i) hx
  | none =>
    intro s hs
    have h : X s ≠ 0 := by
      intro h
      apply hs
      change du X s = 0
      rw [du,carry,eu_at,h,map_zero,mul_zero]
    have e := hx s h
    rw [eps]
    omega

omit [Fintype I] [DecidableEq I] in
theorem reverse_phase (k : Type) [Field k] (p q : ℤ) (c : Option I) :
    χ k ((p+1)*(q+1)) *
      (χ k q * (χ k ((1-eps c)*q) * χ k ((q+eps c)*(p+1-eps c)))) =
      -(χ k p * χ k (eps c*p)) := by
  simp only [← Weight.sign_sum]
  rw [← Weight.sign_step]
  apply Weight.sign_congr
  cases c with
  | some i =>
    rw [eps,show (p+1)*(q+1)+(q+((1-1)*q+(q+1)*(p+1-1))) =
      p+1*p+1 + 2*(p*q+q) by ring]
    omega
  | none =>
    rw [eps,show (p+1)*(q+1)+(q+((1-2)*q+(q+2)*(p+1-2))) =
      p+2*p+1 + 2*(p*q-1) by ring]
    omega

theorem reverse_term (o : Labels I) (c : Option I) (hx : Colour (p+1) X)
    (hy : Colour (q+1) Y) :
    χ k ((p+1)*(q+1)) • (χ k q •
      wedgeL o (rightAct (1-eps c) (q+1) (dual o c) Y) (coord o c X)) =
    -(χ k p • wedgeL o (rightAct (eps c) (p+1) (coord o c) X) (dual o c Y)) := by
  rw [rightAct,rightAct,add_sub_cancel_right,add_sub_cancel_right,
      map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,
      Weight.wedge_swap o (dual_colour o c hy) (coord_colour o c hx)]
  simp only [smul_smul]
  rw [reverse_phase,Weight.negPoly]

/-- CF p.24, both terms of the bracket. The first factor in each is
differentiated from the right. -/
def bracket (o : Labels I) (A : ℤ) (x y : LP k I) : LP k I :=
  ∑ c : Option I,
    (wedgeL o (rightAct (1-eps c) A (dual o c) x) (coord o c y) -
     wedgeL o (rightAct (eps c) A (coord o c) x) (dual o c y))

def bilateral (o : Labels I) (A B : ℤ) (x y : LP k I) : LP k I :=
  muTau o A x y + χ k (A*B) • muTau o B y x

theorem p29 (o : Labels I) (hx : Colour (p+1) X) (hy : Colour (q+1) Y) :
    bilateral o (p+1) (q+1) X Y = χ k p • bracket o (p+1) X Y := by
  rw [bilateral,muTau_right,muTau_right,add_sub_cancel_right,add_sub_cancel_right,bracket]
  simp only [Finset.smul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [reverse_term o c hx hy,smul_sub]
  exact (sub_eq_add_neg _ _).symm

#print axioms dual_colour
#print axioms coord_colour
#print axioms reverse_phase
#print axioms reverse_term
#print axioms p29
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
