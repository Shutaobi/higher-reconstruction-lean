import HigherReconstruction.OddRoofCFSevenHKR
/-! Diagnostic on an actual normalized HKR row. This distinguishes
counting both ordered shuffles from evaluating one invariant pair.
It does not assert that a particular author's notation counts twice. -/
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

open CFSource.Control

/-- The only required row is U₁(1) on the empty ground word, tested
against the literal degree-zero CF signed section. -/
def UsesHKR (R : Table P) (o : Weight.Labels I) : Prop :=
  R [constant I 0] [] =
    Cut.firstSum P o 0 (Cut.keyAtom (constant I 0) (1:k)) Fin.elim0

theorem unit_input (R : Table P) (o : Weight.Labels I) (i : I) (h : UsesHKR R o) :
    ordinary R o 2 (polarized k (test i)) [] (P.u,0) = 1 := by
  rw [scalar_input,h,unit_read,Finsupp.single_eq_same]

theorem unit_output (R : Table P) (o : Weight.Labels I) (i : I)
    (h : UsesHKR R o) (s : Seven R o) :
    binaryOutput R 2 (polarized k (test i)) [] (P.u,0) = 1 := by
  rw [s (by decide) _ (polarized_supported k _ _ (test_poly i)) [] (by simp),
    unit_input R o i h]

/-- If the invariant equation holds, the sum of all ordered shuffles
itself reads 2 on this test. The normalized output and RHS read 1. -/
theorem two_orders (R : Table P) (o : Weight.Labels I) (i : I)
    (h : UsesHKR R o) (s : Seven R o) :
    orderedFaces (test i) (outside (average R)) [] (P.u,0) = 2 := by
  have e := unit_output R o i h s
  rw [output_at,Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul] at e
  have d := congrArg ((2:k) * ·) e
  dsimp only at d
  rwa [← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul,mul_one] at d

theorem distinguish (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (i : I)
    (h : UsesHKR R o) (s : Seven R o) :
    orderedFaces (test i) (outside (average R)) [] (P.u,0) ≠
      orderedFaces (test i) (inside hw (average R) o) [] (P.u,0) := by
  rw [two_orders R o i h s,← input_at hw,unit_input R o i h]
  norm_num

#print axioms unit_input
#print axioms unit_output
#print axioms two_orders
#print axioms distinguish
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
