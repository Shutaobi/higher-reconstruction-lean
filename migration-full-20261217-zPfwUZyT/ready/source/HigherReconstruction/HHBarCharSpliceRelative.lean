import HigherReconstruction.HHBarCharSpliceClosure

/-! A polynomial scalar system canonically yields a relative cocycle.
In particular the arity-zero value is never dropped on restriction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism K.Polys
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D}
variable [Infinite k] {r : ℕ}
set_option maxHeartbeats 900000

namespace System
variable (F : System W p) (r : ℕ)


theorem exists_colour (i : Bool) : ∃ z : D.bar.cycles p, symbol z = restrict (F.co r) i := by
  apply mono_closed W _ _ (fun js w => F.co_grade r i js (word_grade g w))
  intro w hw
  have e := F.cocycle r i w
  have a : previous (fun s => shifted W p (F.co s) i w) r = 0 := by
    cases r with
    | zero => rfl
    | succ n => exact mono_shift W p _ i w hw
  rw [a,sub_zero] at e
  exact e

def colour (i : Bool) : D.bar.cycles p := Classical.choose (F.exists_colour r i)

theorem colour_symbol (i : Bool) : symbol (F.colour r i) = restrict (F.co r) i :=
  Classical.choose_spec (F.exists_colour r i)

def relative : Prism.Relative W p where
  co := F.co
  grade := fun r i s _ _ h => F.co_grade r i s h
  finite := F.co_finite
  restriction i r := F.colour r i
  agrees i r w hw := by rw [F.colour_symbol,restrict_ev _ i w hw]
  cocycle i w r := F.cocycle r i w

theorem colour_read (i : Bool) (v : List A) :
    symbol (F.colour r i) (word v) =
      extract k (L k A) r (fun t => ev (F.f t) i (monochrome k i v)) := by
  rw [F.colour_symbol,(F.test r i _).coeff,restrict_ev _ i _ (mono_valid k i v),mono_tensor]

theorem extends_of_exact (z : D.bar.cycles p)
    (h : ∀ t w, Prism.Mono false w → ev (F.f t) false w = symbol z (tensor w)) :
    Extends F.relative (D.bar.cls p z) := by
  intro s
  have h₀ : F.colour s false = if s = 0 then z else 0 := by
    apply symbol_inj
    apply ext_word
    intro v
    rw [F.colour_read]
    have q : (fun t => ev (F.f t) false (monochrome k false v)) =
        fun _ => symbol z (word v) := by
      funext t
      rw [h t _ (mono_valid k false v),mono_tensor]
    rw [q,extract_const]
    split
    · rfl
    · change 0 = corestrict (0 : V k A)
      rw [map_zero]
  change D.bar.cls p (F.colour s false) = _
  rw [h₀]
  split
  · rfl
  · exact map_zero _

#print axioms relative
#print axioms extends_of_exact
end System
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
