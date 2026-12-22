import HigherReconstruction.HHAngularCFPeriods
/-! For each actual surviving ground graph and each satisfying colour
assignment, the signed ticket value after placement is exactly the
unsimplified mixed-operator expression with its chosen frame. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

variable [LinearOrder K]


def tensor (P : Palette k I) (o : Weight.Labels I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P) (μ : Measure K k b m)
    (G : Graph b m) (c : Colour b m I) : Exterior k I :=
  let coeff := μ.weight G * ((Fintype.card (Choices G c):k) *
    Weight.χ k (eulerMove o (profile j) + exponent G c (exactDegree P j w)))
  let flags := fun t => (arrival G t).map fun e => (flag (c e)).hit k
  coeff • Laurent.wedge P flags (vertices b m) (sample o j w)

theorem direct (P : Palette k I) (o : Weight.Labels I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P) (μ : Measure K k b m)
    (s : Top b m) (c : Colour b m I) :
    contribution P o j w μ s c = tensor P o j w μ (frame s) c := rfl

namespace Flags
variable (D : Ground k m) (v : Slot D.b m → I) (P : Palette k I)
  (o : Weight.Labels I) (j : Fin (D.b+1) → Key I) (w : Fin m → E P)
  (μ : Volumes K k)

def eligible (D : Ground k m) : Eligible D.frame where
  higher := D.higher
  target e := ⟨_,D.ground e⟩
  hit t := by obtain ⟨e,rfl⟩ := D.covers t; exact ⟨e,D.ground e⟩
  val := D.val

theorem single_edge_word (h : Large j)
    (p : binds D.frame (paintEdges D v) (profile j)) :
    move false P.g (degree (wt false P.g) (List.ofFn w) + Geometry.index (List.ofFn j))
      (multiplicity (profile j) • byEdges D P μ ((List.ofFn w).map Prod.fst) (wiring D v)) =
        P.basic.repr (tensor P o j w (μ D.b m) D.frame (paintEdges D v)) := by
  dsimp only [tensor]
  rw [← prefactor_eq P o D.frame _ j w p,orient o P w (eligible D) h p,
    multiply_back,evaluate_wedge D v P o j w h,byEdges,List.map_map,
    ← Nat.cast_smul_eq_nsmul k,map_smul,map_smul,placement D v P j w h,
    smul_smul,mul_left_comm]
  conv_rhs => rw [map_smul]
  rfl

def directSheet : Exterior k I :=
  ∑ v : Slot D.b m → I, if binds D.frame (paintEdges D v) (profile j)
    then tensor P o j w (μ D.b m) D.frame (paintEdges D v) else 0

theorem sheet (h : Large j) (q : serial D.ordering = reverseSlots D.b m) :
    move false P.g (degree (wt false P.g) (List.ofFn w) + Geometry.index (List.ofFn j))
      (piece P μ ((List.ofFn j).map CubicSector.neutral) ((List.ofFn w).map Prod.fst) D) =
        P.basic.repr (directSheet D P o j w μ) := by
  rw [neutralized D P μ _ j h q,directSheet,map_sum,map_sum]
  apply sum_congr rfl
  intro a _
  split
  · rename_i u;exact single_edge_word D a P o j w μ h u
  rw [map_zero,map_zero]

#print axioms direct
#print axioms eligible
#print axioms single_edge_word
#print axioms sheet
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
