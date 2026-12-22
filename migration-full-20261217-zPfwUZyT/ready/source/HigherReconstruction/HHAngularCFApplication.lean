import HigherReconstruction.HHAngularCFSeven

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


namespace Unsuspend
variable {S : Type} (g : S → ℤ)

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

open Grid.Sym.Power

def component : Grid.Table P := fun js =>
  if js = [] then μ P else Grid.Sym.average (row9 o P A.volumes) js

theorem zero_component : component A o P [] = μ P := by simp [component]

theorem invariant_component (j : Fin n → Key I) (hn : 0 < n) :
    component A o P (List.ofFn j) =
      (n.factorial : k)⁻¹ • rowMap (row9 o P A.volumes) n (polarized k j).val := by
  rw [component,if_neg (by simp [Nat.ne_of_gt hn]),← evaluate_fixed,evaluate_word]

theorem taylor_eq :
    TaylorAt A o P = augment (Grid.Sym.average (top o P A.volumes)) := by
  funext js
  by_cases h : js = []
  · subst js; rw [TaylorAt_empty,augment,if_pos rfl]
  rw [TaylorAt_positive A o P _ h,augment,if_neg h,sym_eq A o P,all_slots]

theorem taylor_typed : Typed (TaylorAt A o P) := by
  rw [taylor_eq]
  intro js
  by_cases h : js = []
  · subst js
    rw [augment,if_pos rfl,← Taylor.dg₀_m]
    change ArrayGraded (susp P) 1 _
    exact (Taylor.dg₀ P).grade
  rw [augment,if_neg h]
  exact top_typed A o P js

theorem undo_taylor : undo (TaylorAt A o P) = component A o P := by
  rw [taylor_eq]
  funext js
  by_cases h : js = []
  · subst js; rw [undo,augment,if_pos rfl,multiplication,zero_component]
  change move (susp P) (augment _ js) = _
  rw [augment,if_neg h,component,if_neg h]
  exact congrFun ((move_average (top o P A.volumes)).trans
    (congrArg Grid.Sym.average (by rw [raw9,move_cancel]))) js

/-- CF A.8: real angle table (9), invariant Eq. (7) at all
nonnegative powers and all m, with U₀ the actual product and one
fixed convention for the paired source operator. -/
theorem application {B : Binary k I} (h : Matches o B) :
    Seven B (component A o P) ↔ A5 A o P := by
  rw [← undo_taylor]
  exact seven_iff h (taylor_typed A o P)

#print axioms zero_component
#print axioms invariant_component
#print axioms taylor_eq
#print axioms taylor_typed
#print axioms undo_taylor
#print axioms application
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
