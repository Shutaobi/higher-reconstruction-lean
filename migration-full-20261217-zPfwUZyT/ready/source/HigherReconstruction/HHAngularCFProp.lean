import HigherReconstruction.HHAngularCFRaw9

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


theorem move_cancel (R : Grid.Table P) : undo (undo R) = R := by
  funext js
  exact shunt_twice (susp P) (R js)

theorem move_average (R : Grid.Table P) :
    undo (Grid.Sym.average R) = Grid.Sym.average (undo R) := by
  funext js
  induction js using List.ofFnRec with
  | h n X =>
    rw [undo,Grid.Sym.average_at,Grid.Sym.average_at,map_smul,map_sum]
    simp only [undo,map_smul]

theorem move_iff (f h : Arrays P) (w : List (E P)) :
    move (susp P) f w = move (susp P) h w ↔ f w = h w := by
  constructor
  · intro e
    have h₂ := congrArg ((koszulSign k (twist (susp P) w)) • ·) e
    exact (congrFun (shunt_twice (susp P) f) w).symm.trans
      (h₂.trans (congrFun (shunt_twice (susp P) h) w))
  · exact fun e => congrArg ((koszulSign k (twist (susp P) w)) • ·) e

def Polynomial (hw : 1 < W) (R : Grid.Table P) (B : Binary k I) : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i,0 ≤ (j i).r) → ∀ w : List (E P),
    (∀ x ∈ w,0 ≤ x.2) → target R j w = source hw R B j w

variable {o : Weight.Labels I} {B : Binary k I}

theorem convert_at (hw : 1 < W) (hR : Typed R) (hB : Matches o B)
    (j : Fin n → Key I) (w : List (E P)) :
    target (undo R) j w = source hw (undo R) B j w ↔
    Grid.LHS R j w = Grid.RHS hw R o j w := by
  rw [← move_iff (Grid.LHS R j),move_target hR,move_source hw hB]
  simp only [Pi.neg_apply,neg_inj]

theorem convert_test (hw : 1 < W) (hR : Typed R) (hB : Matches o B) :
    Polynomial hw (undo R) B ↔ PolyTest hw R o := by
  constructor
  · exact fun h n j hj w hW => (convert_at hw hR hB j w).mp (h j hj w hW)
  · exact fun h n j hj w hW => (convert_at hw hR hB j w).mpr (h j hj w hW)

variable [LinearOrder K] (A : Star.Analytic K k) (P : Palette k I)

theorem reference (hw : 1 < W) (hB : Matches o B) :
    Polynomial hw (Grid.Sym.average (row9 o P A.volumes)) B ↔ A5 A o P := by
  have c := convert_test hw (top_typed A o P) hB
  rw [move_average,raw9,move_cancel] at c
  rw [← raw9] at c
  exact c.trans ((Grid.Sym.Power.Slice.polynomial_iff hw (top o P A.volumes) o).trans
    (formula_nine A o P))

#print axioms move_average
#print axioms move_iff
#print axioms convert_at
#print axioms convert_test
#print axioms reference
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
