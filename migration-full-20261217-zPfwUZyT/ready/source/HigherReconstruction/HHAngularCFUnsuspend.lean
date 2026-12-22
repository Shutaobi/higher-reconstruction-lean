import HigherReconstruction.HHAngularCFTyped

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

variable {o : Weight.Labels I}

def undo (F : Grid.Table P) : Grid.Table P :=
  fun js => move (susp P) (F js)

def target (F : Grid.Table P) (j : Fin n → Key I) : Arrays P :=
  Q₂ (susp P) 1 (Grid.index (List.ofFn j)) (μ P) (F (List.ofFn j)) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul (fun i => Grid.atom k (j i)) s •
      Q₂ (susp P) (Grid.index (Grid.sublist j s)) (Grid.index (Grid.sublist j sᶜ))
        (F (Grid.sublist j s)) (F (Grid.sublist j sᶜ)))

abbrev Binary (k I : Type) := Key I → Key I → Key I → k

def Matches (o : Weight.Labels I) (B : Binary k I) : Prop :=
  ∀ i j t, B i j t = -Weight.entry t (Grid.pair o k i j)

def applyPair (hw : 1 < W) (F : Grid.Table P) (B : Binary k I)
    (js ks : List (Key I)) : Arrays P :=
  match js with
  | [i,j] =>
    ∑ t ∈ Grid.lane I hw (Grid.deg i+Grid.deg j) (Weight.wt W i + Weight.wt W j),
      B i j t • F (t::ks)
  | _ => 0

def source (hw : 1 < W) (F : Grid.Table P) (B : Binary k I)
    (j : Fin n → Key I) : Arrays P :=
  ∑ s : Finset (Fin n), koszul (fun i => Grid.atom k (j i)) s •
    applyPair hw F B (Grid.sublist j s) (Grid.sublist j sᶜ)

variable {B : Binary k I}

theorem move_target (hR : Typed R) (j : Fin n → Key I) :
    move (susp P) (Grid.LHS R j) = -target (undo R) j := by
  simp only [Grid.LHS,map_add,map_smul,map_sum,differential (hR _),outside hR,
    smul_neg,sum_neg_distrib,target,undo,neg_add]

theorem move_pair (hw : 1 < W) (hB : Matches o B) (R : Grid.Table P)
    (js ks : List (Key I)) :
    move (susp P) (Grid.inside hw R o js ks) = -applyPair hw (undo R) B js ks := by
  match js with
  | [] | [_] | _::_::_::_ => simp [Grid.inside,applyPair]
  | [i,j] =>
    simp only [Grid.inside,Grid.reducePair,map_sum,map_smul,applyPair,undo,hB i j,
      neg_smul,sum_neg_distrib,neg_neg]

theorem move_source (hw : 1 < W) (hB : Matches o B) (R : Grid.Table P) (j : Fin n → Key I) :
    move (susp P) (Grid.RHS hw R o j) = -source hw (undo R) B j := by
  simp only [Grid.RHS,map_sum,map_smul,move_pair hw hB,source,smul_neg,sum_neg_distrib]

#print axioms move_target
#print axioms move_pair
#print axioms move_source
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
