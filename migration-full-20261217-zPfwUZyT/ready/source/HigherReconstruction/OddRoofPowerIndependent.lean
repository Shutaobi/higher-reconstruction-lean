import HigherReconstruction.OddRoofPowerRead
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

variable {W' : ℕ} [CharZero k]

theorem pairKeys_entry (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (i j t : Key I) :
    pairKeys hw k o i j t = Weight.entry t (pair o k i j) := by
  rw [pairKeys_eq,Finsupp.finset_sum_apply]
  rw [sum_eq_single t]
  · rw [Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  · intro u _ hu
    rw [Finsupp.smul_apply,Finsupp.single_eq_of_ne (Ne.symm hu),smul_zero]
  intro ht
  rw [pair_slice (W:=W) o k i j t (mt (lane_iff hw).mpr ht),zero_smul,Finsupp.zero_apply]

theorem pairKeys_independent (hw : 1 < W) (hw' : 1 < W') (k : Type)
    [Field k] [CharZero k] (o : Weight.Labels I) (i j : Key I) :
    pairKeys hw k o i j = pairKeys hw' k o i j := by
  apply Finsupp.ext
  intro t
  rw [pairKeys_entry,pairKeys_entry]

theorem binary_independent (hw : 1 < W) (hw' : 1 < W') (k : Type)
    [Field k] [CharZero k] (o : Weight.Labels I) :
    binary hw k o = binary hw' k o := by
  simp only [binary,pairKeys_independent hw hw']

theorem insert_independent (hw : 1 < W) (hw' : 1 < W') (k : Type)
    [Field k] [CharZero k] (o : Weight.Labels I) (b : ℕ) :
    insertQ hw k o b = insertQ hw' k o b := by
  simp only [insertQ,splice,binary_independent hw hw']

theorem source_independent (hw : 1 < W) (hw' : 1 < W') (R : Table P)
    (o : Weight.Labels I) (n : ℕ) :
    sourceRead hw R o n = sourceRead hw' R o n := by
  have h (b : ℕ) (e : n = 2+b) : insertAt hw R o n b e = insertAt hw' R o n b e := by
    subst n
    change (evaluate R (1+b)).comp (insertQ hw k o b) =
      (evaluate R (1+b)).comp (insertQ hw' k o b)
    rw [insert_independent hw hw']
  by_cases hn : 2 ≤ n
  · rw [sourceRead,sourceRead,dif_pos hn,dif_pos hn,h]
  rw [sourceRead,sourceRead,dif_neg hn,dif_neg hn]

#print axioms pairKeys_entry
#print axioms pairKeys_independent
#print axioms binary_independent
#print axioms insert_independent
#print axioms source_independent
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
