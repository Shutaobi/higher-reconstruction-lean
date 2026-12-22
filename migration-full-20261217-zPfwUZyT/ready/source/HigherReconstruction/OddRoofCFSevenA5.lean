import HigherReconstruction.OddRoofCFSevenTest
import HigherReconstruction.HHAngularCFA5
import HigherReconstruction.DiagonalAngularStarCharts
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

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

variable [CharZero k]


namespace Indexed

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option synthInstance.maxHeartbeats 180000


theorem seven_iff_polarized (R : Table P) (o : Weight.Labels I) :
    Seven R o ↔ PolarizedIdentity o (average R) := by
  rw [seven_iff (show 1 < 2 by decide)]
  unfold Eight PolarizedIdentity
  simp only [outer_shuffle]
  have he' : ∀ {m : ℕ} (j : Fin m → Key I), innerQ (average R) o j =
      orderedFaces j (inside (W:=2) (by decide) (average R) o) := by
    intro m j
    rw [inner_pairs,Stokes.source_eq,Motion.source_eq (show 1<2 by decide),RHS_ordered]
  simp only [he']
  rfl

theorem average_augment (R : Table P) : average (augment R) = augment (average R) := by
  funext js
  induction js using List.ofFnRec with
  | h n j =>
    cases n with
    | zero => rw [List.ofFn_zero,Sym.nil];rfl
    | succ n =>
      rw [average_at,augment,if_neg (by simp),average_at]
      apply congrArg ((_:k) • ·)
      apply sum_congr rfl
      intro π _
      rw [augment,if_neg (by simp)]

variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

theorem actual_table :
    average (augment (Configuration.raw A o P)) = TaylorAt A o P := by
  rw [average_augment]
  funext js
  rw [augment,TaylorAt,evaluate_word,List.ofFn_get]

theorem seven_iff_A5 :
    Seven (augment (Configuration.raw A o P)) o ↔ A5 A o P := by
  rw [seven_iff_polarized,actual_table,A5]

theorem uses_first : UsesHKR (augment (Configuration.raw A o P)) o := by
  have e (j : Key I) : Configuration.raw A o P [j] = Cut.singleton P o j := by
    rw [← Configuration.raw_eq,← Sym.single ((Cubic.selected A o P).program.table o) j]
    exact Star.singleton_map (Cubic.selected A o P) j
  rw [UsesHKR,augment,if_neg (by simp),e]
  have t := Cut.singleton_at P o (CFSource.Control.constant I 0) (Fin.elim0 : Fin 0 → E P)
  rw [List.ofFn_zero] at t
  simpa only [CFSource.Control.constant,Weight.deg,card_empty,Nat.cast_zero,
    mul_zero,add_zero,sub_add_cancel] using t

theorem exact_control (i : I) (s : A5 A o P) :
    orderedFaces (test i) (outside (TaylorAt A o P)) [] (P.u,0) = 2 ∧
    orderedFaces (test i) (inside (W:=2) (by decide) (TaylorAt A o P) o) [] (P.u,0) = 1 := by
  rw [← actual_table]
  refine ⟨two_orders _ o i (uses_first A o P) ((seven_iff_A5 A o P).mpr s),?_⟩
  rw [← input_at]
  exact unit_input _ o i (uses_first A o P)

#print axioms seven_iff_polarized
#print axioms average_augment
#print axioms actual_table
#print axioms seven_iff_A5
#print axioms uses_first
#print axioms exact_control
end Indexed
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
