import HigherReconstruction.HHAngularCFNet

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross
namespace Matrix
open Grid.CFSource

namespace Polynomial
open Weight.CellLink (joint joint_total joint_total_support joint_width joint_width_support)
variable {p t q r : ℤ} {v u : Exterior k I}

variable (o : Weight.Labels I) (P : Palette k I)

def result (j : Fin (b+1) → Key I) (w : Fin m → E P) : ℤ :=
  Grid.index (List.ofFn j)+1 - m + ∑ i,Taylor.internal P false (w i)

theorem index_formula (j : Fin (b+1) → Key I) (w : Fin m → E P) :
    (∑ i,degrees j w i) - ((reverseSlots b m).length:ℤ) = result P j w := by
  rw [Fintype.sum_sum_type,reverseSlots,Finset.length_sort,card_univ,dimension,
    result,Grid.index,List.map_ofFn,List.sum_ofFn]
  simp only [degrees,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  omega

theorem all_stages (j : Fin (b+1) → Key I) (w : Fin m → E P)
    (hj : ∀ i,0 ≤ (j i).r) (hw : ∀ i,0 ≤ (w i).2)
    (G : Graph b m) (l : List (Slot b m)) :
    iterate o G (degrees j w) l (start o P j w) ∈
      net o ((∑ i,degrees j w i)-(l.length:ℤ)) :=
  progress P G l (origin o P j w hj hw)

variable [LinearOrder K] (A : Star.Analytic K k)
theorem graph9_polynomial (j : Fin (b+1) → Key I) (w : Fin m → E P)
    (hj : ∀ i,0 ≤ (j i).r) (hw : ∀ i,0 ≤ (w i).2) (G : Graph b m) :
    graph9 A o P j w G ∈ basePart o k (result P j w) := by
  rw [graph9,← index_formula]
  exact Submodule.smul_mem _ _ (finish_net (all_stages o P j w hj hw G _))

#print axioms index_formula
#print axioms all_stages
#print axioms graph9_polynomial
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
