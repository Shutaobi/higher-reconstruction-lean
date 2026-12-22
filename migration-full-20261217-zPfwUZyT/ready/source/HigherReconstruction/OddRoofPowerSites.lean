import HigherReconstruction.OddRoofPowerCotensor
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

theorem inside_other (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (js ks : List (Key I)) (h : js.length ≠ 2) :
    inside hw R o js ks = 0 := by
  rw [inside]
  rintro i j rfl
  exact h rfl

theorem vanishes_other (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin n → Key I) (s : Finset (Fin n)) (h : s.card ≠ 2) :
    inside hw R o (sublist X s) (sublist X sᶜ) = 0 := by
  apply inside_other
  rwa [sublist,List.length_map,order_length]

theorem rhs_binary (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin n → Key I) (hn : 2 ≤ n) :
    RHS hw R o X =
      ∑ s : {s : Finset (Fin n) // size s = ⟨2,by omega⟩},
        koszul (fun i => atom k (X i)) s.val •
          inside hw R o (sublist X s.val) (sublist X s.valᶜ) := by
  rw [RHS,← Fintype.sum_fiberwise size,sum_eq_single (⟨2,by omega⟩ : Fin (n+1))]
  · intro i _ hi
    apply sum_eq_zero
    intro s _
    have h : s.val.card ≠ 2 := fun e => hi (s.property.symm.trans (Fin.ext e))
    rw [vanishes_other hw R o X s.val h,smul_zero]
  simp

theorem rhs_small (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin n → Key I) (hn : n < 2) : RHS hw R o X = 0 := by
  apply sum_eq_zero
  intro s _
  have h := (ordered s).bound
  rw [vanishes_other hw R o X s (by omega),smul_zero]

#print axioms inside_other
#print axioms vanishes_other
#print axioms rhs_binary
#print axioms rhs_small
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
