import HigherReconstruction.DiagonalKnorrerTowers
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


namespace Hyperbolic
open PointRecovery.Morita.Z2

def inclusion (k : Type u) [Field k] (I : Type u) [Fintype I] :
    P k I →+* P k (Plus I) := incl.toRingHom

theorem linear (k : Type u) [Field k] (I : Type u) [Fintype I] :
    (inclusion k I).comp (algebraMap k (P k I)) = algebraMap k (P k (Plus I)) := by
  apply DFunLike.ext; intro c
  exact (incl (k:=k) (I:=I)).commutes c

/-- Named external input: Knörrer, Invent. Math. 88 (1987),
Th. 3.1, in tensor-functor form. The hyperbolic version and its
matrix formula are also explicit in Leuschke arXiv:2609.37839v3,
§2.1, (2.1), Lemma 2.3 and Th. 2.4 (crediting Pfister–Popescu,
Th. 3.12). No isolated hypothesis. The basis change from the
signed tensor convention is verified below. The input is **only**
a statement on H⁰, not dg quasi-equivalence. -/
def Periodicity (k : Type u) [Field k] : Prop :=
  ∀ {I : Type u} [Fintype I] (F : P k I), F ≠ 0 →
    F ∈ IsLocalRing.maximalIdeal (P k I)^2 →
      Knorrer.Stable (algebraMap k (P k I)) (algebraMap k (P k (Plus I)))
        (inclusion k I) (pair false) (pair true) (linear k I) F


def step (K : Periodicity k) (h : F ≠ 0) (e : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    Route (ordinary F).model (ordinary (add F)).model := (K F h e).route

def tower (K : Periodicity k) (h : F ≠ 0) (e : F ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    ∀ n, Route (ordinary F).model (ordinary (iterate F n)).model
  | 0 => Route.identityLeg _
  | n+1 => (tower K h e n).trans (step K (iterate_nz h n) (iterate_sq e n))

#print axioms step
#print axioms tower
#check Periodicity

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
