import HigherReconstruction.HHBarDiscStar
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! A concrete normalized star graph (one internal vertex).
All edges are evaluated by genuine exterior derivatives. The optional
Koszul crossing counts are explicit; they cancel on degree-one inputs. -/

namespace Graph.Star
variable {T : Palette k I} {j : ℕ}

def targets (d : Fin j → I) := singletons (List.ofFn d)

theorem targets_hit (d : Fin j → I) (s : List I) (h : s ∈ targets d) : s ≠ [] := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  simp

theorem target_count (v : List I) :
    ((singletons v).map List.length).sum = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change 1 + ((singletons v).map List.length).sum = v.length + 1
    rw [ih, add_comm]

def shape (d : Fin j → I) (hj : 3 ≤ j) : Smith.Profile I where
  valence := [j]
  active := by simp
  cubic := by simpa using hj
  internal := [[]]
  vertices := rfl
  external := targets d
  edges := by rw [targets,target_count];simp
  dimension := by simp [targets,singletons]

abbrev Twists (T : Palette k I) :=
  ∀ j : ℕ, (Fin j → I) → List T.S → T.S → ℤ

def crossing (T : Palette k I) (C : Twists T) (d : Fin j → I) (w : List T.S) :=
  (w.map fun a => T.g a * C j d w a).sum

theorem gen_cross (T : Palette k I) (C : Twists T) (d : Fin j → I) (v : List I) :
    crossing T C d (v.map T.gen) = 0 := by
  have h (u : List I) :
      ((u.map T.gen).map fun a => T.g a * C j d (v.map T.gen) a).sum = 0 := by
    induction u with
    | nil => rfl
    | cons i u ih => rw [List.map_cons,List.map_cons,List.sum_cons,T.gen_degree,zero_mul,zero_add,ih]
  exact h v

def node (T : Palette k I) (C : Twists T) (d : Fin j → I) (hj : 3 ≤ j) (c : k) :
    Summand T where
  shape := shape d hj
  weight w := koszulSign k (crossing T C d w) * (c / (Nat.factorial j:k))
  missed s hs e _ := False.elim (targets_hit d s hs e)

theorem node_gens (T : Palette k I) (C : Twists T) (d : Fin j → I) (hj : 3 ≤ j)
    (c : k) (v : List I) :
    (node T C d hj c).eval (v.map T.gen) =
      (c / (Nat.factorial j:k)) • ordered T d (v.map T.gen) := by
  simp only [Summand.eval,node,gen_cross,sign_zero,one_mul,shape,inside,hit]
  rfl

end Graph.Star

#print axioms Graph.Star.node_gens
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
