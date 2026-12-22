import HigherReconstruction.DiagonalCrossEvaluation
import HigherReconstruction.DiagonalJetFull

/-!
# The actual simultaneous conclusion in the common ambient category
The restriction to the full ordered pair X = F(K), L = F(K_{−W}) is
recorded by its ordinary specialized two-object k-linear cocycles. The
overlap at X must be the original (not a newly chosen) restriction along
the actual quasi-isomorphism. At L we ask just the definition of evaluation
on the empty path. No restriction injectivity at the pair, relative lift,
or pre-imposed equality between the two evaluations is used.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500

structure PairRestriction (C : Chart T b) (M : Restriction A b X)
    (W : Potential k T) (L₀ : D₀) where
  identify : DiagonalClasses.H ((deform C.ad W.order W.weight).full (-1) (-1)) 0 ≃+
    CategoryTheory.End L₀
  pair : A.HH (-1) → Cocycle (twistOdd C.ad W.order W.weight) (-1)
  overlap : ∀ x, (comparison C.ad).equiv (-1) ((source C.ad).bar.cls (-1) ((pair x).atObj false)) =
    M.restrict (-1) x
  eval : ∀ x, (A.action x).value L₀ = identify (C.evalTwist W (pair x))

variable {W : Potential k T} {L₀ : D₀} (P₀ : PairRestriction C M W L₀)

theorem pull_pair (x : (fullSource b').bar.HH (-1)) :
    (source C.ad).bar.cls (-1) ((P₀.pair ((N.equ hN (-1)).symm x)).atObj false) =
      pull C.ad M N hM hN (-1) x := by
  apply ((comparison C.ad).equiv (-1)).injective
  rw [P₀.overlap,pull_spec]

theorem action_pair (x : (fullSource b').bar.HH (-1)) :
    (A.action ((N.equ hN (-1)).symm x)).value L₀ =
      P₀.identify (Family.atTwist (deform C.ad W.order W.weight) C.ad (-1) (-1)
        ((source C.ad).bar.chi (-1) (C.transform W (-1) (pull C.ad M N hM hN (-1) x)))) := by
  rw [P₀.eval,C.specialized_eval,C.pull_pair M N hM hN P₀ x]

include C' hM hN in
theorem coordinate_vanishing :
    ∃ W : Potential k T, ∀ (L₀ : D₀), PairRestriction C M W L₀ →
      ∀ i : J₀, (A.action ((N.equ hN (-1)).symm (Vector.z b' i))).value L₀ = 0 := by
  obtain ⟨V,h⟩ := C.actual_cancel C' M N hM hN
  refine ⟨V,fun L P₀ i => ?_⟩
  rw [C.action_pair M N hM hN P₀]
  have e := h i
  unfold coords at e
  rw [e,map_zero,map_zero]

/-- The ordinary target coordinate is a global scalar transformation.
Its restriction to the stabilized residue field is its strict 0-ary class.
No assumption about its value at L is made. -/
structure Scalars (N : Restriction A b' Y) where
  scalar : J₀ → A.HH (-1)
  atPoint : ∀ i, N.restrict (-1) (scalar i) = Vector.z b' i

theorem scalar_eq (s : Scalars N) (i : J₀) :
    (N.equ hN (-1)).symm (Vector.z b' i) = s.scalar i :=
  (N.equ hN (-1)).symm_apply_eq.mpr (s.atPoint i).symm

include C' hM hN in
theorem scalar_vanishing (s : Scalars N) :
    ∃ W : Potential k T, ∀ (L₀ : D₀), PairRestriction C M W L₀ →
      ∀ i : J₀, (A.action (s.scalar i)).value L₀ = 0 := by
  obtain ⟨V,h⟩ := C.coordinate_vanishing C' M N hM hN
  exact ⟨V,fun L₀ P₀ i => by rw [← scalar_eq N hN s i]; exact h L₀ P₀ i⟩

#print axioms pull_pair
#print axioms action_pair
#print axioms coordinate_vanishing
#print axioms scalar_vanishing
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
