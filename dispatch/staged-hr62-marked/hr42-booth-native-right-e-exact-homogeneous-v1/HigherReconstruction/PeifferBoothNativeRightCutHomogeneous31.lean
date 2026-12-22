import HigherReconstruction.PeifferBoothNativeRightChainCut31
import HigherReconstruction.DiagonalBRTVBoundedHom

/-! Every homogeneous right-linear family has its same-component e-cut.
Keep the precise integer target convention used by the original Θ.
Only component restriction is asserted here, not the dg Hom laws. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open Characteristic.K.HExt.Polar.BRTV
universe u

abbrev NativeRightHomogeneous31 {Λ : Type u} [Ring Λ]
    (D E : NativeRightCochain31 Λ) (p : ℤ) :=
  ∀ i : ℤ, D.X i →ₗ[Λᵐᵒᵖ] E.X (BoundedCoh.target i p)

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) {D E : NativeRightCochain31 (Module.End T G)}

def nativeRightCutHomogeneous31 (p : ℤ) (f : NativeRightHomogeneous31 D E p) :
    ∀ i : ℤ, (C.nativeRightCochainCut31 D).X i →ₗ[T]
      (C.nativeRightCochainCut31 E).X (BoundedCoh.target i p) :=
  fun i => C.nativeRightCutMap31 (f i)

theorem nativeRightCutHomogeneous_app_val31 (p : ℤ) (f : NativeRightHomogeneous31 D E p)
    (i : ℤ) (x : C.NativeRightCut31 (D.X i)) :
    (C.nativeRightCutHomogeneous31 p f i x).val = f i x.val :=
  C.nativeRightCutMap_val31 (f i) x

theorem nativeRightCutHomogeneous_chain31 (f : NativeRightChain31 D E) :
    C.nativeRightCutHomogeneous31 0 f.app = (C.nativeRightChainCut31 f).app := rfl

#print axioms nativeRightCutHomogeneous31
#print axioms nativeRightCutHomogeneous_app_val31
#print axioms nativeRightCutHomogeneous_chain31
end HigherReconstruction.FiniteQuotient.Corner
