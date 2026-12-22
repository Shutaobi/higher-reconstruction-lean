import HigherReconstruction.OddRoofPowerTagged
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

def size (s : Finset (Fin n)) : Fin (n+1) := ⟨s.card,Nat.lt_succ_of_le (ordered s).bound⟩

def cutsAt (a b : ℕ) :
    {s : Finset (Fin (a+b)) // size s = ⟨a,by omega⟩} ≃ Cuts a b :=
  (Equiv.subtypeEquivRight (fun s => (show size s = ⟨a,by omega⟩ ↔ s.card = a from
    Fin.ext_iff))).trans (fixed (a+b) a)

theorem piece_at [CharZero k] (R : Table P) (X : Fin (a+b) → Key I) :
    piece R a b (delta k (Key I) a b (polarized k X).val) =
      ∑ s : {s : Finset (Fin (a+b)) // size s = ⟨a,by omega⟩},
        Norm.packet k (shifts X) (fun t => average R (sublist X t)) s.val := by
  rw [deconcatenate,map_sum,← Equiv.sum_comp (cutsAt a b)]
  apply sum_congr rfl
  intro s _
  rw [map_smul,piece_word,left_take,right_drop,Norm.packet,Norm.level_keys,Norm.level_keys]
  have hs : s.val.card = a := congrArg Fin.val s.property
  rw [show (cutsAt a b s).val = unshuffle s.val by rfl]
  have hl := take_unshuffle X s.val
  have hr := drop_unshuffle X s.val
  rw [hs] at hl hr
  rw [hl,hr]
  rfl

def byLength (R : Table P) (n a b : ℕ) (h : n = a+b) :
    Space k (Key I) n →ₗ[k] Norm.Two k (Arrays P) := by
  subst n
  exact (piece R a b).comp (delta k (Key I) a b)

theorem byLength_at [CharZero k] (R : Table P) (X : Fin n → Key I) (a b : ℕ)
    (h : n = a+b) :
    byLength R n a b h (polarized k X).val =
      ∑ s : {s : Finset (Fin n) // size s = ⟨a,by omega⟩},
        Norm.packet k (shifts X) (fun t => average R (sublist X t)) s.val := by
  subst n
  exact piece_at R X

/-- Deconcatenate in every degree, keeping the two Taylor outputs in order and
including both endpoint cuts. The zeroth Taylor coefficient is the actual
table entry at the empty word (the background product is kept separate). -/
def corestrict (R : Table P) (n : ℕ) : Space k (Key I) n →ₗ[k] Norm.Two k (Arrays P) :=
  ∑ t : Fin (n+1), byLength R n t.val (n-t.val) (by omega)

theorem corestrict_at [CharZero k] (R : Table P) (X : Fin n → Key I) :
    corestrict R n (polarized k X).val = (Norm.rowTensor (average R) X).val := by
  rw [corestrict,LinearMap.sum_apply]
  simp only [byLength_at]
  exact Fintype.sum_fiberwise size (Norm.packet k (shifts X) (fun t => average R (sublist X t)))

#print axioms cutsAt
#print axioms piece_at
#print axioms byLength_at
#print axioms corestrict_at
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
