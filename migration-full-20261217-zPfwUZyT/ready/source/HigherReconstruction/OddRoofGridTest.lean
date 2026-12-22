import HigherReconstruction.OddRoofGridBlocks
/-! A finite monomial criterion for the full off-shell identity.
Array equality still quantifies over all normalized ground words.
No mixed graph identity is asserted without its explicit test. -/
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

variable [CharZero k] {n : ℕ}

def LHS (R : Table P) (j : Fin n → Key I) : Arrays P :=
  dAt P .even (index (List.ofFn j)) (R (List.ofFn j)) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul (fun i => atom k (j i)) s •
      outside R (sublist j s) (sublist j sᶜ))

def RHS (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (j : Fin n → Key I) : Arrays P :=
  ∑ s : Finset (Fin n), koszul (fun i => atom k (j i)) s •
    inside hw R o (sublist j s) (sublist j sᶜ)

def Test (hw : 1 < W) (R : Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ} (j : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (j i)) → LHS R j = RHS hw R o j

variable (hw : 1 < W) {R : Table P} (g : Certified W R)

theorem raw_read (o : Weight.Labels I) (j : Fin n → Key I) (h : ∀ i, 1 ≤ Weight.wt W (j i)) :
    Probe.raw (series hw g) o (fun i => atom k (j i)) = LHS R j - RHS hw R o j := by
  have hj : Good W (List.ofFn j) := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h i
  simp only [Probe.raw,all_letters,out_letters,recover hw g hj,sub_part,
    fun s => outside_read hw g (sub_good h s) (sub_good h sᶜ),
    fun s => inside_read hw g o (sub_good h s) (sub_good h sᶜ),LHS,RHS]

theorem test_iff : Test hw R o ↔ Probe.OnAtoms (series hw g) o := by
  constructor
  · intro h n j hj
    rw [raw_read hw g o j hj,h j hj,sub_self]
  intro h n j hj
  exact sub_eq_zero.mp ((raw_read hw g o j hj).symm.trans (h j hj))

theorem dg_of_test (u : Flip W R) (a : Test hw R o) : (series hw g).DG o :=
  full_dg hw g u ((test_iff hw g).mp a)

#print axioms raw_read
#print axioms test_iff
#print axioms dg_of_test
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
