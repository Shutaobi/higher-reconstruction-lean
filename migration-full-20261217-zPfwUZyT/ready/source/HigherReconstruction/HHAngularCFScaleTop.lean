import HigherReconstruction.HHAngularCFScaleInv
import HigherReconstruction.HHAngularCFUniform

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


namespace ChartScale
variable (t : kˣ)

variable [LinearOrder K] (A : Star.Analytic K k)
  (o : Weight.Labels I) (P : Palette k I)

/-- Bare angle without normalisation. The chosen chart, determinant,
order, orientation and scalar embedding are unchanged. -/
def bare : Volumes K k := fun b m =>
  ⟨A.chart b m,A.zero b m,A.scalar⟩

def fullTurn : kˣ := Units.mk0 (A.scalar A.τ) ((map_ne_zero A.scalar).mpr A.nonzero)

theorem fullTurn_ne : A.scalar A.τ ≠ 0 := (fullTurn A).ne_zero

theorem normalized_circle : A.scalar (A.τ / A.τ) = 1 := by rw [div_self A.nonzero,map_one]

theorem times (b m : ℕ) :
    factor (fullTurn A) (b+1) m = A.scalar (A.τ ^ Fintype.card (Slot b m)) := by
  rw [factor,show dimension (b+1) m = (Fintype.card (Slot b m):ℤ) by
    rw [dimension,Angle.dimension];omega,zpow_natCast,map_pow]
  rfl

theorem bare_weight (G : Graph b m) :
    (bare A b m).weight G = factor (fullTurn A) (b+1) m * (A.volumes b m).weight G := by
  rw [times,Measure.weight,Measure.weight]
  change A.scalar (A.chart b m _) = _ * A.scalar (A.chart b m _ / A.τ ^ Fintype.card (Slot b m))
  rw [← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ A.nonzero)]

theorem bare_integral (j : Fin (b+1) → Key I) (w : Fin m → E P) :
    integral P o j w (bare A b m) =
      factor (fullTurn A) (b+1) m • integral P o j w (A.volumes b m) := by
  rw [integral,integral,smul_sum]
  apply sum_congr rfl
  intro t _
  simp only [contribution,bare_weight,mul_assoc,mul_smul]

theorem bare_eq :
    top o P (bare A) = rescale (fullTurn A) (top o P A.volumes) := by
  funext js w
  match js with
  | [] => simp only [top,rescale,dial,Pi.zero_apply,smul_zero]
  | a::l => simp only [rescale,dial,top,bare_integral,map_smul,List.length_cons]

open Grid.Sym.Power Grid.Sym.Power.Slice
theorem unscaled_iff (s : StarPort A o P) :
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum (top o P (bare A)) n z w =
        A.scalar A.τ • ordinary (top o P (bare A)) o n z w) ↔ A5 A o P := by
  rw [bare_eq,← uniform A o P s]
  exact polynomial_rescale (fullTurn A) A o P

#print axioms fullTurn_ne
#print axioms normalized_circle
#print axioms times
#print axioms bare_weight
#print axioms bare_integral
#print axioms bare_eq
#print axioms unscaled_iff
end ChartScale
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
