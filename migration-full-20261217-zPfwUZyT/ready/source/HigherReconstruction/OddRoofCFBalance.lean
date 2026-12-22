import HigherReconstruction.OddRoofCFExtra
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


theorem vertical_phase (k : Type) [Field k] (p q : ℤ) :
    χ k p * χ k ((p+1)*q) = -χ k ((p+1)*(q+1)) := by
  rw [← Weight.sign_sum,← Weight.sign_step]
  apply Weight.sign_congr
  rw [show (p+1)*(q+1)+1 = p+(p+1)*q+2 by ring]
  omega

theorem reverse_vertical (o : Labels I) (hx : Colour (p+1) X) (hy : Colour (q+1) Y) :
    χ k p • wedgeL o (dL none X) (contractL o none Y) =
    χ k ((p+1)*(q+1)) • vertical o Y X := by
  rw [Weight.wedge_swap o (Weight.d_colour none hx) (Weight.contraction_colour o hy none),
    smul_smul,vertical_phase,Weight.negPoly,vertical,eu,map_neg,smul_neg]

theorem signed_half (o : Labels I) (hx : Colour (p+1) X) (hy : Colour (q+1) Y) :
    χ k p • Weight.halfL o X Y =
    χ k ((p+1)*(q+1)) • vertical o Y X + χ k p • horizontal o X Y := by
  rw [Weight.half_formula,Fintype.sum_option,smul_add,reverse_vertical o hx hy]
  rfl

theorem flip_phase (k : Type) [Field k] (p q : ℤ) :
    χ k ((p+1)*(q+1)) * χ k q = -(χ k p * χ k (p*q)) := by
  rw [← Weight.sign_sum,← Weight.sign_sum,← Weight.sign_step]
  apply Weight.sign_congr
  rw [show (p+1)*(q+1)+q = p+p*q+1+2*q by ring]
  omega

theorem split_pair (o : Labels I) (p q : ℤ) (X Y : LP k I) :
    χ k p • Weight.br o p q X Y =
    χ k p • Weight.halfL o X Y +
      χ k ((p+1)*(q+1)) • (χ k q • Weight.halfL o Y X) := by
  change χ k p • (Weight.halfL o X Y - χ k (p*q) • Weight.halfL o Y X) = _
  rw [smul_sub,smul_smul,smul_smul,flip_phase,Weight.negPoly]
  exact sub_eq_add_neg _ _

theorem direct_sum (o : Labels I) (hx : Colour (p+1) X) (hy : Colour (q+1) Y) :
    direct o p X Y + χ k ((p+1)*(q+1)) • direct o q Y X =
      χ k p • Weight.br o p q X Y := by
  rw [split_pair,signed_half o hx hy,signed_half o hy hx,
    direct,direct,smul_add,smul_add,extra_reverse o hx hy,
    smul_add,mul_comm (q+1) (p+1),
    smul_smul (χ k ((p+1)*(q+1))) (χ k ((p+1)*(q+1))),
    Weight.sign_square,one_smul]
  abel

theorem bilateral_sum (o : Labels I) (hx : Colour (p+1) X) (hy : Colour (q+1) Y) :
    bilateral o (p+1) (q+1) (rebase k I X) (rebase k I Y) =
      rebase k I (χ k p • Weight.br o p q X Y) := by
  rw [bilateral,rebase_edge,rebase_edge,← map_smul,← map_add,direct_sum o hx hy]

#print axioms vertical_phase
#print axioms reverse_vertical
#print axioms signed_half
#print axioms flip_phase
#print axioms split_pair
#print axioms direct_sum
#print axioms bilateral_sum
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
