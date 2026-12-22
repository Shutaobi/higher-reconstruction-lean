import HigherReconstruction.PeifferNodeAddVariable
import HigherReconstruction.PeifferNodeResidualMatch

/-! # Coordinate law for w²-uv and the missing residual variable s -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries
universe u
abbrev Line (_ : Type u) := ULift.{u} Unit
abbrev Plane (k : Type u) := Option (Line k)
abbrev Space (k : Type u) := Option (Plane k)
abbrev Axes (k : Type u) := Option (Space k)
variable (k : Type u) [Field k]
def sq : Axes k := none
def y : Axes k := some none
def z : Axes k := some (some none)
def s : Axes k := some (some (some ⟨()⟩))

def widen : Option Unit ≃ Plane k := Equiv.optionCongr Equiv.ulift.symm

def chartV : PowerSeries (O k) ≃ₐ[k] MvPowerSeries (Plane k) k :=
  (minus k (O k)).trans (step (AlgEquiv.refl (A₁:=MvPowerSeries Unit k) (R:=k)) (widen k))

theorem chartV_X : chartV k PowerSeries.X = -X none := by
  change step (AlgEquiv.refl (A₁:=MvPowerSeries Unit k) (R:=k)) (widen k)
    (PowerSeries.rescale (-1) PowerSeries.X) = _
  rw [PowerSeries.rescale_neg_one_X,map_neg,step_X]
  rfl

theorem chartV_CX : chartV k (PowerSeries.C PowerSeries.X) = X (some ⟨()⟩) := by
  change step (AlgEquiv.refl (A₁:=MvPowerSeries Unit k) (R:=k)) (widen k)
    (PowerSeries.rescale (-1) (PowerSeries.C PowerSeries.X)) = _
  rw [rescale_constant]
  exact step_inner _ (widen k) (show (X () : MvPowerSeries Unit k) = X () from rfl)

def chartU : Triple k ≃ₐ[k] MvPowerSeries (Space k) k :=
  step (chartV k) (Equiv.refl _)

def coordinates : Residual.Disk k ≃ₐ[k] MvPowerSeries (Axes k) k :=
  step (chartU k) (Equiv.refl _)

theorem coord_w : coordinates k PowerSeries.X = X (sq k) := step_X _ _
theorem coord_u : coordinates k (PowerSeries.C PowerSeries.X) = X (y k) :=
  step_inner _ _ (step_X (chartV k) (Equiv.refl _))
theorem coord_v : coordinates k (PowerSeries.C (PowerSeries.C PowerSeries.X)) = -X (z k) :=
  step_neg _ _ (step_neg (chartV k) (Equiv.refl _) (chartV_X k))
theorem coord_s : coordinates k (PowerSeries.C (PowerSeries.C (PowerSeries.C PowerSeries.X))) =
    X (s k) :=
  step_inner _ _ (step_inner (chartV k) (Equiv.refl _) (chartV_CX k))

def quad : MvPowerSeries (Axes k) k := X (y k)*X (z k)+X (sq k)*X (sq k)

theorem transformed : coordinates k (Division.relation PowerSeries.X) = quad k := by
  rw [Division.relation,Division.uv,map_mul PowerSeries.C,map_sub,map_mul,map_mul,
    coord_w,coord_u,coord_v,mul_neg,sub_neg_eq_add,add_comm]
  rfl

#print axioms coordinates
#print axioms coord_s
#print axioms transformed
end HigherReconstruction.ResidueDual.Node.Chart
