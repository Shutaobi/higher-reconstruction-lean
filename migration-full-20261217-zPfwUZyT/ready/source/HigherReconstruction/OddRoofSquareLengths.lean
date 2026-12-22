import HigherReconstruction.OddRoofSquareDecode
import HigherReconstruction.OddRoofSquareRelative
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
namespace Square


theorem shrink (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (x : Space k (Key I) n) (h : 2 ≤ n) :
    ∃ y : Space k (Key I) (n-1),
      embed k (Key I) (n-1) y = D hw k o (embed k (Key I) n x) := by
  obtain ⟨b,rfl⟩ : ∃ b, n = 2+b := ⟨n-2,by omega⟩
  rw [show 2+b-1 = 1+b by omega]
  exact ⟨orderedQ hw k o b x,LinearMap.congr_fun (commute hw k o b) x⟩

theorem other_length (k : Type) [Field k] (X : List A) (h : X.length ≠ 1) :
    BarCoderivation.corestrict (word (k:=k) X) = 0 := by
  rw [BarCoderivation.corestrict_word]
  match X with
  | [] => rfl
  | [_] => exact (h rfl).elim
  | _::_::_ => rfl

theorem coembed_zero (k A : Type) [Field k] (h : n ≠ 1) :
    BarCoderivation.corestrict.comp (embed k A n) = 0 := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,embed_word,LinearMap.zero_apply]
  exact other_length k _ ((List.length_ofFn.trans_ne h))

theorem short_zero (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (x : Space k (Key I) n) (h : n < 2) :
    D hw k o (embed k (Key I) n x) = 0 :=
  LinearMap.congr_fun (short_space hw k o h) x

theorem core_other (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (x : Space k (Key I) n) (h : n ≠ 3) :
    BarCoderivation.corestrict (D hw k o (D hw k o (embed k (Key I) n x))) = 0 := by
  by_cases hs : n < 2
  · rw [short_zero hw k o x hs,map_zero,map_zero]
  obtain ⟨y,hy⟩ := shrink hw k o x (by omega)
  rw [← hy]
  by_cases ht : n-1 < 2
  · rw [short_zero hw k o y ht,map_zero]
  obtain ⟨z,hz⟩ := shrink hw k o y (by omega)
  rw [← hz]
  exact LinearMap.congr_fun (coembed_zero k (Key I) (n:=n-1-1) (by omega)) z

def wordP (k : Type) [Field k] [CharZero k] (X : Fin n → Key I) : Words k (Key I) :=
  embed k (Key I) n (polarized k X).val

theorem all_core (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin n → Key I) :
    BarCoderivation.corestrict (twiceD hw k o (wordP k X)) = 0 := by
  rw [twice_val,wordP,map_smul]
  by_cases h : n = 3
  · subst n
    rw [core_three,smul_zero]
  rw [core_other hw k o _ h,smul_zero]

#print axioms shrink
#print axioms other_length
#print axioms coembed_zero
#print axioms short_zero
#print axioms core_other
#print axioms all_core
end Square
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
