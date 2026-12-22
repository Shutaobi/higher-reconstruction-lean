import HigherReconstruction.OddRoofSpinCoder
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

def readRows (R : Table P) : Words k (Key I) →ₗ[k] Arrays P :=
  Finsupp.linearCombination k (fun w => R (FreeMonoid.toList w))

theorem readRows_word (R : Table P) (w : List (Key I)) :
    readRows R (word w) = R w := by
  change Finsupp.linearCombination k (fun u => R (FreeMonoid.toList u))
    (Finsupp.single (FreeMonoid.ofList w) 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
  rfl

theorem read_embed (R : Table P) (n : ℕ) :
    (readRows R).comp (embed k (Key I) n) = rowMap R n := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,embed_word,readRows_word,row_eval]

variable [CharZero k]
/-- Corestrict the genuine insertion coderivation to the raw Taylor row. -/
def afterD (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (n : ℕ) :
    Inv k I n →ₗ[k] Arrays P :=
  ((n-1).factorial:k)⁻¹ • (readRows R).comp
    ((D hw k o).comp ((embed k (Key I) n).comp (Inv k I n).subtype))

theorem afterD_long (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (z : Inv k I (2+b)) :
    afterD hw R o (2+b) z = evaluate R (1+b) (insertQ hw k o b z) := by
  rw [afterD,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    Submodule.subtype_apply,← invariant,← LinearMap.comp_apply,read_embed,
    show 2+b-1 = 1+b by omega,evaluate_fixed]

theorem afterD_eq (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (n : ℕ) :
    afterD hw R o n = sourceRead hw R o n := by
  apply LinearMap.ext
  intro z
  by_cases hn : 2 ≤ n
  · rw [sourceRead,dif_pos hn]
    have e (b : ℕ) (he : n = 2+b) :
        afterD hw R o n z = insertAt hw R o n b he z := by
      subst n
      exact afterD_long hw R o z
    exact e _ _
  rw [sourceRead,dif_neg hn,LinearMap.zero_apply,afterD,LinearMap.smul_apply,
    LinearMap.comp_apply,← LinearMap.comp_assoc,short_space hw k o (by omega),
    LinearMap.zero_comp,LinearMap.zero_apply,map_zero,smul_zero]

theorem afterD_ordinary (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (n : ℕ) :
    afterD hw R o n = ordinary R o n := by
  rw [afterD_eq,ordinary,source_independent hw (show 1 < 2 by decide)]

theorem polynomial_bar (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    (∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 0 ≤ (X i).r) → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → LHS (average R) X w = RHS hw (average R) o X w) ↔
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum R n z w = afterD hw R o n z w) := by
  simp only [afterD_ordinary]
  exact polynomial_iff hw R o

#print axioms readRows_word
#print axioms read_embed
#print axioms afterD_long
#print axioms afterD_eq
#print axioms afterD_ordinary
#print axioms polynomial_bar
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
