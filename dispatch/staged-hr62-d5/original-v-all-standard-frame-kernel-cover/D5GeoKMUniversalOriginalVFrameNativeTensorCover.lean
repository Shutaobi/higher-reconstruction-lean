import D5GeoKMUniversalOriginalVFrameCutCover
import Mathlib.RingTheory.TensorProduct.Basic

/-!
For any one of the sixteen original v-side standard affine graph cuts,
its native pullback is the tensor product along the actual marked old
ring map. The square used for field-point incidence is now proved by
the tensor universal maps, not supplied as an external condition. The
closure is taken only in the original universal ring, before pullback.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal W4NativeSpecialization
open scoped TensorProduct
universe u v
variable (K : Type u) [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (frame : Fin 4 → Bool)

def actualOriginalVFrameOldCoeff : OldVChart K →+* ActualOriginalVFrameCut K frame :=
  (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))).comp MvPolynomial.C

local instance originalFrameOldAlgebra : Algebra (OldVChart K) (ActualOriginalVFrameCut K frame) :=
  (actualOriginalVFrameOldCoeff K frame).toAlgebra
local instance originalNativeVAlgebra : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra

abbrev ActualOriginalVFrameNativeTensor :=
  ActualOriginalVFrameCut K frame ⊗[OldVChart K] VChart c i

local instance actualOriginalVFrameNativeTensorRing :
    CommRing (ActualOriginalVFrameNativeTensor K c i frame) := Algebra.TensorProduct.instCommRing

def actualOriginalVFrameNativeLeft :
    ActualOriginalVFrameCut K frame →ₐ[OldVChart K] ActualOriginalVFrameNativeTensor K c i frame where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' _ := rfl
def actualOriginalVFrameNativeRight :
    VChart c i →ₐ[OldVChart K] ActualOriginalVFrameNativeTensor K c i frame :=
  Algebra.TensorProduct.includeRight

/-- The square uses the actual quotient coefficient arrow and the
actual old-to-native marked Cartan arrow. -/
theorem actualOriginalVFrameNativeTensor_square :
    (actualOriginalVFrameNativeLeft K c i frame).toRingHom.comp (actualOriginalVFrameOldCoeff K frame) =
      (actualOriginalVFrameNativeRight K c i frame).toRingHom.comp (w4OldNative c i) :=
  (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap :
    (Algebra.TensorProduct.includeLeftRingHom :
      ActualOriginalVFrameCut K frame →+* ActualOriginalVFrameNativeTensor K c i frame).comp
      (algebraMap (OldVChart K) (ActualOriginalVFrameCut K frame)) =
      (Algebra.TensorProduct.includeRight :
        VChart c i →ₐ[OldVChart K] ActualOriginalVFrameNativeTensor K c i frame).toRingHom.comp
        (algebraMap (OldVChart K) (VChart c i)))

/-- An arbitrary residue point of the actual native tensor cut belongs
to one of the five original pivot frames, without assuming a separately
supplied scalar comparison. -/
theorem actualOriginalVFrameNativeTensor_pivot_cover {F : Type v} [Field F]
    (p : ActualOriginalVFrameNativeTensor K c i frame →+* F) :
    ∃ r : Fin 5, OnResidualPivot
      (fun j => p (actualOriginalVFrameNativeLeft K c i frame
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
          (actualOriginalVFrameU K frame j))))
      (fun j => p (actualOriginalVFrameNativeLeft K c i frame
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
          (actualOriginalVFrameV K frame j)))) r := by
  let point := p.comp (actualOriginalVFrameNativeLeft K c i frame).toRingHom
  let native := p.comp (actualOriginalVFrameNativeRight K c i frame).toRingHom
  have h : point.comp (actualOriginalVFrameOldCoeff K frame) =
      native.comp (w4OldNative c i) :=
    congrArg (fun q : OldVChart K →+* ActualOriginalVFrameNativeTensor K c i frame => p.comp q)
      (actualOriginalVFrameNativeTensor_square K c i frame)
  exact actualOriginalVFrame_native_pivot_cover K c i frame point native h

#print axioms actualOriginalVFrameNativeTensor_square
#print axioms actualOriginalVFrameNativeTensor_pivot_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
