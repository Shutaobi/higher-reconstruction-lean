import HigherReconstruction.DiagonalBRTVNativeCochainCoefficientTensor21
import Mathlib.RingTheory.Flat.Basic

/-! Flatness supplies precisely the missing native cycle lifting and
detection. The map stays the tensor of the original kernel inclusion. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain)
open DiagonalClasses (cycles)
open scoped TensorProduct
universe u v w
variable {A : Type u} [CommRing A]
variable (B : Type v) [CommRing B] [Algebra A B] [Module.Flat A B]

theorem nativeCoefficientTensorCycles_bij21 (D : Cochain.{u,w} A) (n : ℤ) :
    Function.Bijective (nativeCoefficientTensorCycles21 B D n) := by
  constructor
  · have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M:=B)
      (cycles D n).subtype Subtype.val_injective
    intro x y h
    exact hinj (congrArg Subtype.val h)
  · have hd : Function.Exact (((cycles D n).subtype).lTensor B) ((D.d n).lTensor B) :=
      Module.Flat.lTensor_exact B (D.d n).exact_subtype_ker_map
    intro z
    have hz : (D.d n).lTensor B z.val = 0 := z.property
    obtain ⟨x,hx⟩ := (hd z.val).mp hz
    exact ⟨x,Subtype.ext hx⟩

#print axioms nativeCoefficientTensorCycles_bij21

end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
end
