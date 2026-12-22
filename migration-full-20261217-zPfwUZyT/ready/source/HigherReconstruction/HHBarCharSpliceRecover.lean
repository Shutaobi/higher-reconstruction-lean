import HigherReconstruction.HHBarCharSplicePolyZ
import HigherReconstruction.HHBarCharSpliceRelative

/-! Evaluation after coefficient extraction recovers both actual
specialized colours, with no replacement of a cycle by a class. -/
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

theorem recover_basis (i : Bool) (t : k) (w : List A) :
    symbol (fiber F.relative i t) (word w) = ev (F.f t) i (monochrome k i w) := by
  let y := restrictZ F.relative i
  have h : Poly (fun s => ev (F.f s) i (monochrome k i w)) :=
    (F.test 0 i _).poly
  obtain ⟨P,e⟩ := h
  have eq : y.co.readPolynomial w = (P : ℕ →₀ L k A) := by
    apply Finsupp.ext
    intro n
    change symbol (F.colour n i) (word w) = P n
    rw [F.colour_read,←e,extract_section]
  have c := congrFun (source_read y w) t
  change symbol (y.specialize t) (word w) = sections k (L k A) (y.co.readPolynomial w) t at c
  rw [eq] at c
  rw [←restrictZ_specialize]
  exact c.trans (congrFun e t)

theorem recover (i : Bool) (t : k) :
    symbol (fiber F.relative i t) = restrict (F.f t) i := by
  apply ext_word
  intro w
  rw [F.recover_basis,restrict_ev _ _ _ (mono_valid k i w),mono_tensor]

theorem recover_ev (i : Bool) (t : k) (w : Prism.Path k A) (h : Prism.Mono i w) :
    ev (F.f t) i w = symbol (fiber F.relative i t) (tensor w) := by
  rw [F.recover,restrict_ev _ _ _ h]

#print axioms recover_ev
#print axioms recover
end System
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
