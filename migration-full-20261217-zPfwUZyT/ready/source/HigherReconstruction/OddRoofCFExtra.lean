import HigherReconstruction.OddRoofCFBilateral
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


def horizontal (o : Labels I) (x y : LP k I) : LP k I :=
  ∑ i : I, wedgeL o (dL (some i) x) (contractL o (some i) y)

def vertical (o : Labels I) (x y : LP k I) : LP k I :=
  wedgeL o (contractL o none x) (eu y)

def extra (o : Labels I) (x y : LP k I) : LP k I :=
  wedgeL o (contractL o none x) (pickη y)

def direct (o : Labels I) (p : ℤ) (x y : LP k I) : LP k I :=
  vertical o x y + extra o x y + χ k p • horizontal o x y

/-- The extra contribution differentiates the u factor of the other
Euler generator. It need not vanish on a single directed graph. -/
theorem rebase_edge (o : Labels I) (p : ℤ) (x y : LP k I) :
    muTau o (p+1) (rebase k I x) (rebase k I y) =
      rebase k I (direct o p x y) := by
  rw [muTau_split,add_sub_cancel_right,contraction_u,du,eu_rebase,
    carry_cancel,← rebase_wedge,map_add (wedgeL o _),direct,
    map_add,map_add,map_smul,vertical,extra,horizontal,map_sum]
  simp only [map_add,dx_rebase,contraction_x,rebase_wedge]

theorem extra_left (o : Labels I) (hx : Colour (p+1) X) (Y : LP k I) :
    extra o X Y = χ k p • wedgeL o (η k I)
      (wedgeL o (contractL o none X) (contractL o none Y)) := by
  rw [extra,← pick_at o Y,← Weight.wedge_assoc,
    Weight.wedge_swap o (Weight.contraction_colour o hx none) (eta_colour k I),
    mul_one,map_smul,LinearMap.smul_apply,Weight.wedge_assoc]

theorem extra_phase (k : Type) [Field k] (p q : ℤ) :
    χ k ((p+1)*(q+1)) * (χ k q * χ k (q*p)) = -χ k p := by
  rw [← Weight.sign_sum,← Weight.sign_sum,← Weight.sign_step]
  apply Weight.sign_congr
  rw [show (p+1)*(q+1)+(q+q*p) = p+1+2*(p*q+q) by ring]
  omega

theorem extra_reverse (o : Labels I) (hx : Colour (p+1) X) (hy : Colour (q+1) Y) :
    χ k ((p+1)*(q+1)) • extra o Y X = -extra o X Y := by
  rw [extra_left o hy X,extra_left o hx Y,Weight.wedge_swap o
      (Weight.contraction_colour o hy none) (Weight.contraction_colour o hx none),
      map_smul]
  simp only [smul_smul]
  rw [extra_phase,Weight.negPoly]

#print axioms rebase_edge
#print axioms extra_left
#print axioms extra_phase
#print axioms extra_reverse
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
