import HigherReconstruction.OddRoofNormPackets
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


namespace Norm
open Submodule
variable {V A : Type} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]


omit [Fintype I] [DecidableEq I] in
theorem level_keys (X : Fin n → Key I) (s : Finset (Fin n)) :
    level (shifts X) s = index (sublist X s) := by
  rw [level,Probe.order_sum,index,sublist,List.map_map]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem level_letters (x : Fin n → Letter k I) (s : Finset (Fin n)) :
    level (fun i => shift (x i)) s = out (part x s) := by
  rw [level,Probe.order_sum,out,part,List.map_map]
  rfl

def rowTensor (R : Table P) (X : Fin n → Key I) :=
  allSplits k (shifts X) (fun s => R (sublist X s))

def seriesTensor (T : Series P W) (x : Fin n → Letter k I) :=
  allSplits k (fun i => shift (x i)) (fun s => T.U (part x s))

variable [CharZero k]

theorem evaluate_rows (R : Table P) (X : Fin n → Key I) :
    Q₂ (cochain P) (cochain_symmetric P) (rowTensor R X) =
      (2:k)⁻¹ • ∑ s : Finset (Fin n), koszul (fun i => atom k (X i)) s •
        outside R (sublist X s) (sublist X sᶜ) := by
  rw [rowTensor,Q₂_all]
  apply congrArg ((2:k)⁻¹ • ·)
  apply sum_congr rfl
  intro s _
  rw [level_keys,level_keys,cochain_eval,unshuffle_sign]
  rfl

theorem evaluate_series (T : Series P W) (x : Fin n → Letter k I) :
    Q₂ (cochain P) (cochain_symmetric P) (seriesTensor T x) =
      (2:k)⁻¹ • ∑ s : Finset (Fin n), koszul x s • T.outgoing (part x s) (part x sᶜ) := by
  rw [seriesTensor,Q₂_all]
  apply congrArg ((2:k)⁻¹ • ·)
  apply sum_congr rfl
  intro s _
  rw [level_letters,level_letters,cochain_eval,letter_sign]
  rfl

theorem LHS_Q₂ (R : Table P) (X : Fin n → Key I) :
    LHS R X = dAt P .even (index (List.ofFn X)) (R (List.ofFn X)) +
      Q₂ (cochain P) (cochain_symmetric P) (rowTensor R X) := by
  rw [evaluate_rows]
  rfl

theorem inside_Q₂ (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (a b : Key I) (ks : List (Key I)) :
    inside hw R o [a,b] ks =
      ∑ t ∈ lane I hw (deg a+deg b) (Weight.wt W a+Weight.wt W b),
        Weight.entry t (Q₂ (poly k o) (poly_symmetric k o)
          (invariant (deg a) (deg b) (Cut.keyAtom a (1:k)) (Cut.keyAtom b (1:k)))) •
          R (t::ks) := by
  rw [inside,reducePair]
  apply sum_congr rfl
  intro t _
  rw [Q₂_on_pair]
  rfl

theorem test_iff_Q₂ (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    Test hw R o ↔ ∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (X i)) →
      dAt P .even (index (List.ofFn X)) (R (List.ofFn X)) +
        Q₂ (cochain P) (cochain_symmetric P) (rowTensor R X) =
      orderedFaces X (inside hw R o) := by
  simp only [Test,LHS_Q₂,RHS_ordered]

#print axioms level_keys
#print axioms level_letters
#print axioms evaluate_rows
#print axioms evaluate_series
#print axioms LHS_Q₂
#print axioms inside_Q₂
#print axioms test_iff_Q₂
end Norm
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
