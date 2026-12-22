import HigherReconstruction.HHBarCharSplicePolyZ
import HigherReconstruction.HHBarCharSpliceRelative

/-! An explicit extension on the entire complex of polynomial
cycles. The restriction is equal on the nose, before cohomology. -/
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

variable (J : ∀ t : k, Gauge.Lift W E t) (hJ : Poly (fun t => (J t).v))
  (x : Prism.PolyZ D p)

def spread (hJ : Poly (fun t => (J t).v)) (x : Prism.PolyZ D p) : System W p where
  f t := readout (J t) (x.specialize t)
  poly i s v := vary (fun t => coeval (x.specialize t)) (poly_eval x) (poly_line J hJ i s v)
  grade t i s _ _ hv := readout_grade (J t) (x.specialize t) i s hv
  scalar t i w := scalar_cocycle (J t) (x.specialize t) i w

theorem strict_extension (r : ℕ) :
    (spread J hJ x).relative.restriction false r = x.z r := by
  change (spread J hJ x).colour r false = _
  apply symbol_inj
  apply ext_word
  intro w
  rw [System.colour_read,← source_coeff]
  apply congrArg (extract k _ r)
  funext t
  change ev (readout (J t) (x.specialize t)) false _ = _
  rw [read_false _ _ _ (mono_valid _ _ _),mono_tensor]

include hJ in
theorem onto : Prism.RestrictionOnto W := by
  intro p x
  refine ⟨(spread J hJ x).relative,⟨fun _ => 0,?_⟩,?_⟩
  · intro w
    refine ⟨0,fun n _ => ?_⟩
    change corestrict (0 : V k A) = 0
    exact map_zero _
  · intro r
    change D.bar.diff (p-1) 0 =
      ((spread J hJ x).relative.restriction false r).val - (x.z r).val
    rw [strict_extension,sub_self,map_zero]

#print axioms strict_extension
#print axioms onto
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
