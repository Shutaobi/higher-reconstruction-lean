import HigherReconstruction.OddRoofCFHorizontal
import HigherReconstruction.OddRoofCFFinite
import HigherReconstruction.HHAngularGraphMixed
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

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 

namespace Relabel
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
open HigherReconstruction.FormalSeriesPartial
open Weight.CellLink (joint joint_eq joint_total joint_total_support)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle (aerialInput)
set_option synthInstance.maxHeartbeats 180000

variable {a : Option I → ℕ} {d : ℤ} {v : Exterior k I}


def counts (j : Key I) : Option I → ℕ
  | some i => j.e i
  | none => (eta j.s).toNat

def spend (a : Option I → ℕ) (c : Option I) : Option I → ℕ :=
  fun j => if j=c then a j - 1 else a j

def power (a : Option I → ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a (some i))

def coefficient (k : Type) [Field k] (a : Option I → ℕ) (b : ℤ × Finset I) : LP k I :=
  blade (b.2.map Function.Embedding.some)
    (mon b.1 (MvPowerSeries.monomial (power a) (1:k)))

def attach (k : Type) [Field k] (o : Labels I) (n : ℕ) : LP k I →ₗ[k] LP k I :=
  if n = 0 then LinearMap.id else (wedgeL o).flip (η k I)

omit [DecidableEq I] in
theorem power_at (a : Option I → ℕ) (i : I) : power a i = a (some i) := rfl

theorem power_counts (j : Key I) : power (counts j) = j.e := by
  ext i
  rfl

omit [Fintype I] in
theorem count_bound (j : Key I) : counts j none ≤ 1 := by
  rw [counts,Weight.eta]
  split <;> decide

variable [CharZero k]

def slot (o : Labels I) (a : Option I → ℕ) : Exterior k I →ₗ[k] LP k I :=
  (attach k o (a none)).comp ((joint o k).constr k (coefficient k a))

theorem slot_joint (o : Labels I) (a : Option I → ℕ) (b : ℤ × Finset I) :
    slot (k:=k) o a (joint o k b) = attach k o (a none) (coefficient k a b) := by
  rw [slot,LinearMap.comp_apply,Module.Basis.constr_basis]

theorem input_joint (o : Labels I) (k : Type) [Field k] [CharZero k] (j : Key I) :
    aerialInput o k j = joint o k (j.r+eta j.s,j.s.eraseNone) := by
  rw [joint_eq]
  rfl

theorem start (o : Labels I) (k : Type) [Field k] [CharZero k] (j : Key I) :
    ordinary k o j = phase k o j • slot o (counts j) (aerialInput o k j) := by
  rw [input_joint,slot_joint,ordinary,body,body_support,coefficient,power_counts,attach,counts]
  dsimp only
  by_cases h : none ∈ j.s
  · rw [if_pos h,Weight.eta,if_pos h,if_neg (by decide)]
    rfl
  rw [if_neg h,Weight.eta,if_neg h,if_pos (show Int.toNat 0 = 0 by decide)]
  rfl

omit [Fintype I] [CharZero k] in
theorem move (k : Type) [Field k] (o : Labels I) {n : ℕ} (j : Fin n → Key I) :
    (∏ i, phase k o (j i)) =
      χ k (∑ i, eta (j i).s * (aboveCount o none (j i).s : ℤ)) := by
  generalize (univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty => simp [Weight.χ]
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,Weight.sign_sum,ih];rfl

#print axioms power_at
#print axioms power_counts
#print axioms count_bound
#print axioms slot_joint
#print axioms input_joint
#print axioms start
#print axioms move
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
