import HigherReconstruction.OddRoofGridKeys
/-! A finite quadrature rule with ordered inputs. The same key list
will be fed into the graph formula; the execution map is linear in
the table and in each separate input slot. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}


abbrev Table (P : Palette k I) := List (Key I) → Arrays P

variable {R : Table P} (hW : 1 < W) (m : ℕ)

def step (P : Palette k I) (l : Letter k I) : Table P →ₗ[k] Table P where
  toFun R js := ∑ j ∈ keys I hW l.1 m, Weight.entry j l.2 • R (js++[j])
  map_add' R S := by
    funext js
    simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c R := by
    funext js
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum,smul_comm c]

def run (P : Palette k I) : Word k I → Table P →ₗ[k] Table P
  | [] => LinearMap.id
  | l::v => (step hW m P l).comp (run P v)

def eval (R : Table P) (u : Word k I) := run hW m P u R []

theorem run_append (u v : Word k I) (R : Table P) :
    run hW m P (u++v) R = run hW m P u (run hW m P v R) := by
  induction u with
  | nil => rfl
  | cons l u ih => rw [List.cons_append,run,run,LinearMap.comp_apply,ih];rfl

theorem eval_snoc (u : Word k I) (l : Letter k I) (R : Table P) :
    eval hW m R (u++[l]) = eval hW m (step hW m P l R) u := by
  rw [eval,run_append]
  rfl

theorem step_add (R : Table P) (x y : LP k I) (p : ℤ) :
    step hW m P (p,x+y) R = step hW m P (p,x) R + step hW m P (p,y) R := by
  funext js
  simp only [step,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,map_add,add_smul,sum_add_distrib]

theorem step_scale (R : Table P) (c : k) (x : LP k I) (p : ℤ) :
    step hW m P (p,c • x) R = c • step hW m P (p,x) R := by
  funext js
  simp only [step,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,map_smul,
    smul_eq_mul,mul_smul,smul_sum]

theorem eval_add (R : Table P) (u v : Word k I) (p : ℤ) (x y : LP k I) :
    eval hW m R (u++(p,x+y)::v) =
      eval hW m R (u++(p,x)::v) + eval hW m R (u++(p,y)::v) := by
  simp only [eval,run_append,run,LinearMap.comp_apply,step_add,map_add,Pi.add_apply]

theorem eval_scale (R : Table P) (u v : Word k I) (p : ℤ) (c : k) (x : LP k I) :
    eval hW m R (u++(p,c • x)::v) = c • eval hW m R (u++(p,x)::v) := by
  simp only [eval,run_append,run,LinearMap.comp_apply,step_scale,map_smul,Pi.smul_apply]

#print axioms run_append
#print axioms eval_snoc
#print axioms step_add
#print axioms step_scale
#print axioms eval_add
#print axioms eval_scale
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
