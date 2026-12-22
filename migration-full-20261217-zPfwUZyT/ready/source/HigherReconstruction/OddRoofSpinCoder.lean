import HigherReconstruction.OddRoofSpinBar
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

namespace Bar
variable [CharZero k]
theorem commute_basis (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (X : Fin (2+b) → Key I) :
    embed k (Key I) (1+b) (orderedQ hw k o b (basisWord k X)) =
      D hw k o (word (List.ofFn X)) := by
  rw [orderedQ,LinearMap.sum_apply,map_sum,D,insertionBar_word,site_sum X _ (other hw k o)]
  exact sum_congr rfl (fun j _ => seam hw k o j X)

theorem commute (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (b : ℕ) :
    (embed k (Key I) (1+b)).comp (orderedQ hw k o b) =
      (D hw k o).comp (embed k (Key I) (2+b)) := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,LinearMap.comp_apply,embed_word,commute_basis]

theorem invariant (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b)) :
    embed k (Key I) (1+b) (insertQ hw k o b z).val =
      D hw k o (embed k (Key I) (2+b) z.val) := by
  rw [← orderedQ_restrict,← LinearMap.comp_apply,commute,LinearMap.comp_apply]

theorem short (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (w : List (Key I)) (h : w.length < 2) : D hw k o (word w) = 0 := by
  rw [D,insertionBar_word,← List.sum_toFinset _ (insertionSites_nodup w)]
  apply sum_eq_zero
  rintro ⟨l,m,r⟩ hp
  have e := (mem_insertionSites.mp (List.mem_toFinset.mp hp)).1
  have hl := congrArg List.length e
  rw [List.length_append,List.length_append] at hl
  apply other
  change m.length ≠ 2
  omega

theorem short_space (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (h : n < 2) : (D hw k o).comp (embed k (Key I) n) = 0 := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,embed_word,LinearMap.zero_apply]
  exact short hw k o _ (by rwa [List.length_ofFn])

theorem coLeibniz (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b)) :
    deconcat (embed k (Key I) (1+b) (insertQ hw k o b z).val) =
    TensorProduct.map (D hw k o) LinearMap.id (deconcat (embed k (Key I) (2+b) z.val)) +
    TensorProduct.map (parity grade) (D hw k o) (deconcat (embed k (Key I) (2+b) z.val)) := by
  rw [invariant]
  exact Relative.apply (insertion_odd grade (binaryOnly hw k o)) _

theorem allCuts (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b)) :
    (∑ i : Fin ((1+b)+1), projectCut k (Key I) (1+b) i.val ((1+b)-i.val) (by omega)
      (insertQ hw k o b z).val) =
    (let v := ∑ i : Fin ((2+b)+1), projectCut k (Key I) (2+b) i.val ((2+b)-i.val) (by omega) z.val
     TensorProduct.map (D hw k o) LinearMap.id v + TensorProduct.map (parity grade) (D hw k o) v) := by
  have e := coLeibniz hw o z
  rw [← LinearMap.comp_apply deconcat,coalgebra,LinearMap.sum_apply,
    ← LinearMap.comp_apply deconcat,coalgebra,LinearMap.sum_apply] at e
  exact e

#print axioms commute_basis
#print axioms commute
#print axioms invariant
#print axioms short
#print axioms short_space
#print axioms coLeibniz
#print axioms allCuts
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
