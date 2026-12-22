import HigherReconstruction.OddRoofCFOrdinary
import HigherReconstruction.OddRoofCFDerivative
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


/-- Coordinate degrees before the two suspensions in T(A)[1].
The u axis has degree 2, the exterior coordinates have degree 1. -/
def eps : Option I → ℤ
  | none => 2
  | some _ => 1

def partialU (k I : Type) [Field k] [DecidableEq I] : LP k I →ₗ[k] LP k I where
  toFun := du
  map_add' x y := by
    funext s
    rw [du,carry,eu_at,Pi.add_apply,map_add,mul_add]
    change _ = du x s + du y s
    rw [du,du,carry,carry,eu_at,eu_at]
  map_smul' c x := by
    funext s
    change du (c • x) s = c • du x s
    rw [du,du,carry,carry,eu_at,eu_at,Pi.smul_apply,map_smul]
    exact mul_smul_comm c _ _

def dual (o : Labels I) : Option I → LP k I →ₗ[k] LP k I
  | none => contractL o none
  | some i => dL (some i)

def coord (o : Labels I) : Option I → LP k I →ₗ[k] LP k I
  | none => partialU k I
  | some i => contractL o (some i)

/-- CF p.27 τ on a homogeneous first factor of unshifted degree A.
The second operator passes that factor with the tensor Koszul sign. -/
def tau (k : Type) [Field k] (o : Labels I) (A : ℤ) :
    (LP k I ⊗[k] LP k I) →ₗ[k] LP k I ⊗[k] LP k I :=
  ∑ c : Option I, (χ k (eps c) * χ k ((-eps c)*A)) •
      TensorProduct.map (dual o c) (coord o c)

def muTau (o : Labels I) (A : ℤ) (x y : LP k I) : LP k I :=
  TensorProduct.lift (wedgeL o) (tau k o A (x ⊗ₜ[k] y))

theorem muTau_explicit (o : Labels I) (A : ℤ) (x y : LP k I) :
    muTau o A x y = ∑ c : Option I,
      (χ k (eps c) * χ k ((-eps c)*A)) • wedgeL o (dual o c x) (coord o c y) := by
  rw [muTau,tau,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro c _
  rw [LinearMap.smul_apply,TensorProduct.map_tmul,map_smul,TensorProduct.lift.tmul]

theorem muTau_split (o : Labels I) (A : ℤ) (x y : LP k I) :
    muTau o A x y = wedgeL o (contractL o none x) (du y) +
      χ k (A-1) • ∑ i : I, wedgeL o (dL (some i) x) (contractL o (some i) y) := by
  rw [muTau_explicit,Fintype.sum_option,Finset.smul_sum]
  congr 1
  · rw [eps,← Weight.sign_sum,show χ k (2 + -2*A) = 1 from if_pos (by omega),one_smul]
    rfl
  apply sum_congr rfl
  intro i _
  rw [eps,← Weight.sign_sum,show χ k (1 + -1*A) = χ k (A-1) from Weight.sign_congr (by omega)]
  rfl

/-- CF p.24, a right derivative of degree r on a homogeneous argument
of unshifted degree A, written using its left derivative. -/
def rightAct (r A : ℤ) (L : LP k I →ₗ[k] LP k I) (x : LP k I) : LP k I :=
  χ k (r * (A-1)) • L x

theorem right_phase (k : Type) [Field k] (A r : ℤ) :
    χ k r * χ k ((-r)*A) = χ k (A-1) * χ k ((1-r)*(A-1)) := by
  rw [← Weight.sign_sum,← Weight.sign_sum]
  apply Weight.sign_congr
  rw [show A-1 + (1-r)*(A-1) = r + -r*A + 2*(A-1) by ring]
  omega

theorem muTau_right (o : Labels I) (A : ℤ) (x y : LP k I) :
    muTau o A x y = χ k (A-1) • ∑ c : Option I,
      wedgeL o (rightAct (1-eps c) A (dual o c) x) (coord o c y) := by
  rw [muTau_explicit,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [right_phase,rightAct,map_smul,LinearMap.smul_apply,smul_smul]

#print axioms partialU
#print axioms muTau_explicit
#print axioms muTau_split
#print axioms right_phase
#print axioms muTau_right
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
