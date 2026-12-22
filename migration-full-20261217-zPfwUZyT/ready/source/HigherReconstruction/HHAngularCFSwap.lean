import HigherReconstruction.HHAngularCFDerivatives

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

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

variable (P : Palette k I)
def onVertex (t : List (Slot b m)) : List (Hit k I) :=
  (t.filter fun i => G.dst i = v).map (fun i => (flag (c i)).hit k)

theorem onVertex_cons (t : List (Slot b m)) :
    onVertex G c v (e::t) =
      if G.dst e = v then (flag (c e)).hit k :: onVertex G c v t
      else onVertex G c v t := by
  by_cases h : G.dst e = v <;> simp [onVertex,h]

theorem act_scalar (a : k) (t : List (Hit k I)) (x : Exterior k I) :
    Laurent.incoming P (a • x) t = a • Laurent.incoming P x t := by
  induction t generalizing x with
  | nil => rfl
  | cons u t ih =>
    simp only [Laurent.incoming,List.foldl_cons,map_smul]
    exact ih _

theorem onVertex_append (l r : List (Slot b m)) (x : Exterior k I) :
    Laurent.incoming P x (onVertex G c v (l++r)) =
      Laurent.incoming P (Laurent.incoming P x (onVertex G c v l)) (onVertex G c v r) := by
  rw [Laurent.incoming,onVertex,List.filter_append,List.map_append,List.foldl_append];rfl

def phase : ℤ := if G.dst e = v then shared G c e f else 0

theorem swap_action (x : Exterior k I) (l r : List (Slot b m)) :
    Laurent.incoming P x (onVertex G c v (l++e::f::r)) =
      Weight.χ k (phase G c e f v) • Laurent.incoming P x (onVertex G c v (l++f::e::r)) := by
  rw [onVertex_append,onVertex_append]
  simp only [onVertex_cons,phase,shared]
  by_cases t : G.dst e = v
  · rw [if_pos t,if_pos t,if_pos t]
    by_cases s : G.dst f = v
    · rw [if_pos s,if_pos s,if_pos (t.trans s.symm)]
      let y := Laurent.incoming P x (onVertex G c v l)
      change Laurent.incoming P (stepAt P (c f) (stepAt P (c e) y)) (onVertex G c v r) =
        _ • Laurent.incoming P (stepAt P (c e) (stepAt P (c f) y)) (onVertex G c v r)
      rw [swap_step,act_scalar]
    simp [s,show G.dst e ≠ G.dst f from fun u => s (u.symm.trans t),Weight.χ]
  simp [t,Weight.χ]

def volume (t : List (Slot b m)) (x : Inputs (Vertex b m) k I) :=
  Laurent.wedge P (fun v => onVertex G c v t) (vertices b m) x

theorem wedge_scale {V : Type} (a : V → ℤ) (l : List V) (x y : V → Exterior k I)
    (h : ∀ v,x v = Weight.χ k (a v) • y v) :
    (l.map x).prod = Weight.χ k ((l.map a).sum) • (l.map y).prod := by
  induction l with
  | nil => simp [Weight.χ]
  | cons v l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      List.sum_cons,h v,ih,Weight.sign_sum,mul_smul,smul_mul_assoc,mul_smul_comm]

theorem swap_volume (x : Inputs (Vertex b m) k I) (l r : List (Slot b m)) :
    volume G c P (l++e::f::r) x =
      Weight.χ k (shared G c e f) • volume G c P (l++f::e::r) x := by
  have u : ((vertices b m).map (phase G c e f)).sum = shared G c e f := by
    rw [← List.sum_toFinset _ vertices_unique,vertices_complete]
    simp [phase]
  rw [← u,volume,volume,Laurent.wedge,Laurent.wedge]
  exact wedge_scale _ _ _ _ (fun v => swap_action G c e f v P _ _ _)

#print axioms onVertex_cons
#print axioms act_scalar
#print axioms onVertex_append
#print axioms swap_action
#print axioms wedge_scale
#print axioms swap_volume
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
