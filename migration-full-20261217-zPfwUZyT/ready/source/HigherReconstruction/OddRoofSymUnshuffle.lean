import HigherReconstruction.OddRoofSymPolynomial
import HigherReconstruction.OddRoofGridTest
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


def blocks (s : Finset (Fin n)) := Probe.order s ++ Probe.order sᶜ

theorem order_length (s : Finset (Fin n)) : (Probe.order s).length = s.card := by
  have e : (Probe.order s).toFinset = s := by ext t; simp [Probe.order_mem]
  exact (List.toFinset_card_of_nodup (Probe.order_unique s)).symm.trans (congrArg _ e)

theorem length_blocks (s : Finset (Fin n)) : (blocks s).length = n := by
  rw [blocks,List.length_append,order_length,order_length,card_add_card_compl,
    Fintype.card_fin]

def unindex (s : Finset (Fin n)) (i : Fin n) : Fin n :=
  (blocks s).get (Fin.cast (length_blocks s).symm i)

theorem list_unindex (s : Finset (Fin n)) : List.ofFn (unindex s) = blocks s := by
  refine List.ext_getElem (by rw [List.length_ofFn,length_blocks]) ?_
  intro i _ _
  rw [List.getElem_ofFn]
  rfl

theorem onto (s : Finset (Fin n)) : Function.Surjective (unindex s) := by
  intro i
  change ∃ j, unindex s j = i
  rw [← List.mem_ofFn,list_unindex,blocks,List.mem_append,Probe.order_mem,
    Probe.order_mem,mem_compl]
  exact em _

def unshuffle (s : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (unindex s) (Finite.surjective_iff_bijective.mp (onto s))

theorem unshuffle_list (s : Finset (Fin n)) : List.ofFn (unshuffle s) = blocks s :=
  list_unindex s

omit [Fintype I] [DecidableEq I] in
theorem unshuffle_keys (X : Fin n → Key I) (s : Finset (Fin n)) :
    List.ofFn (X ∘ unshuffle s) = sublist X s ++ sublist X sᶜ := by
  rw [← List.map_ofFn,unshuffle_list,blocks,List.map_append]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem unshuffle_letters (x : Fin n → Letter k I) (s : Finset (Fin n)) :
    List.ofFn (x ∘ unshuffle s) = part x s ++ part x sᶜ := by
  rw [← List.map_ofFn,unshuffle_list,blocks,List.map_append]
  rfl

#print axioms length_blocks
#print axioms list_unindex
#print axioms onto
#print axioms unshuffle_list
#print axioms unshuffle_keys
#print axioms unshuffle_letters
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
