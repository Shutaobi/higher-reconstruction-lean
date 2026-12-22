import HigherReconstruction.HHAngularCFHits
/-! The ordered product of all remaining coefficients agrees with the
true Laurent wedge, including all shifts contributed by the inputs. -/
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

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]

variable (D : Ground k m) (v : Slot D.b m → I) (P : Palette k I)
  (o : Weight.Labels I) (j : Fin (D.b+1) → Key I) (w : Fin m → E P)

def localValue (u : Vertex D.b m) :=
  Laurent.incoming P (sample o j w u)
    ((arrival D.frame u).map fun e => (flag (paintEdges D v e)).hit k)

theorem outer (i : Fin m) : localValue D v P o j w (.inr i) =
    Graph.hit (received D v i) (P.basic (w i)) := receive_at D v P i _

theorem inner (h : Large j) (i : Fin (D.b+1)) :
    localValue D v P o j w (.inl i) = period k (j i).r • (1:Exterior k I) := by
  have e : arrival D.frame (.inl i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e _ t
    simp only [decide_eq_true_iff,D.ground,reduceCtorEq] at t
  rw [localValue,e,List.map_nil]
  exact unit_coefficient o h i

theorem period_prod (g : Fin n → ℤ) :
    (List.ofFn fun i => period k (g i) • (1:Exterior k I)).prod =
      period k (List.ofFn g).sum • (1:Exterior k I) := by
  induction n with
  | zero => exact (one_smul (Periodic k) (1:Exterior k I)).symm
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.sum_cons,ih (fun i => g i.succ),
      smul_mul_assoc,one_mul,← mul_smul,periods]

def total : ℤ :=
  (List.ofFn fun i => (j i).r).sum + ((List.ofFn w).map Prod.snd).sum

theorem evaluate_wedge (h : Large j) :
    Laurent.wedge P (fun u => (arrival D.frame u).map
        (fun e => (flag (paintEdges D v e)).hit k)) (vertices D.b m) (sample o j w) =
      period k (total D P j w) • Graph.run P (columns m (wiring D v))
        ((List.ofFn w).map Prod.fst) := by
  change ((vertices D.b m).map (localValue D v P o j w)).prod = _
  rw [vertices,List.map_append,List.prod_append,List.map_map,List.map_map,
    ← List.ofFn_id,← List.ofFn_id,List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,id,inner D v P o j w h,outer]
  rw [period_prod (fun i => (j i).r),ordered_prod P w (received D v),
    smul_mul_assoc,one_mul,← mul_smul,periods,all_orders]
  rfl

#print axioms inner
#print axioms outer
#print axioms period_prod
#print axioms evaluate_wedge
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
