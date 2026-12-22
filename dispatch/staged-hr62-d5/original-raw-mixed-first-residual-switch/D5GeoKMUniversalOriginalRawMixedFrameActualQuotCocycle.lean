import D5GeoKMUniversalOriginalRawMixedFrameAllDenseRead

/-! The actual graph-closure quotient transitions over the common first
reciprocal open. The three legs are induced by the same ambient scheme
coordinates (both first orientation and all four residual flips).
Proof of the cocycle on the actual quotient, not just on its ambient
counts for all 2×16 frames, with no extra residual localizer. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u v

private def quotientKernelReadMap {A : Type u} [CommRing A] {B : Type v} [CommRing B]
    (F G : A →+* B) (e : A →+* A) (h : G.comp e = F) :
    ActualGraphCut.Cut F →+* ActualGraphCut.Cut G :=
  Ideal.Quotient.lift (RingHom.ker F) ((ActualGraphCut.cutRead G).comp e) (by
    intro x hx
    change (Ideal.Quotient.mk (RingHom.ker G)) (e x) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply RingHom.mem_ker.mpr
    exact (DFunLike.congr_fun h x).trans (RingHom.mem_ker.mp hx))

private theorem quotientKernelReadMap_mk {A : Type u} [CommRing A] {B : Type v} [CommRing B]
    (F G : A →+* B) (e : A →+* A) (h : G.comp e = F) (x : A) :
    quotientKernelReadMap F G e h (ActualGraphCut.cutRead F x) = ActualGraphCut.cutRead G (e x) :=
  Ideal.Quotient.lift_mk _ _ _

private theorem quotientKernelReadMap_comp {A : Type u} [CommRing A] {B : Type v} [CommRing B]
    (F G H : A →+* B) (e f g : A →+* A)
    (he : G.comp e = F) (hf : H.comp f = G) (hg : H.comp g = F)
    (h : f.comp e = g) :
    (quotientKernelReadMap G H f hf).comp (quotientKernelReadMap F G e he) =
      quotientKernelReadMap F H g hg := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change quotientKernelReadMap G H f hf (quotientKernelReadMap F G e he (ActualGraphCut.cutRead F x)) =
    quotientKernelReadMap F H g hg (ActualGraphCut.cutRead F x)
  rw [quotientKernelReadMap_mk F G, quotientKernelReadMap_mk G H, quotientKernelReadMap_mk F H]
  exact congrArg (ActualGraphCut.cutRead H) (DFunLike.congr_fun h x)

variable (K : Type u) [Field K] [CharZero K]

local instance actualRawProjectiveFrameCutRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Localization.Away (denominator (FirstRawProjectiveReciprocal K) J)))

abbrev ActualRawProjectiveFrameCut (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :=
  ActualGraphCut.Cut (actualRawProjectiveFrameDense K a J)

def actualRawProjectiveFrameCutTransition (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    ActualRawProjectiveFrameCut K a J →+* ActualRawProjectiveFrameCut K b J :=
  quotientKernelReadMap (actualRawProjectiveFrameDense K a J) (actualRawProjectiveFrameDense K b J)
    (actualRawProjectiveFrameTransition K a b J) (actualRawProjectiveFrameTransition_same_dense K a b J hab)

theorem actualRawProjectiveFrameCutTransition_mk (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) (x : ActualRawMixedFrameAmbient K J) :
    actualRawProjectiveFrameCutTransition K a b J hab (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K a J) x) =
      ActualGraphCut.cutRead (actualRawProjectiveFrameDense K b J) (actualRawProjectiveFrameTransition K a b J x) :=
  quotientKernelReadMap_mk (actualRawProjectiveFrameDense K a J) (actualRawProjectiveFrameDense K b J)
    (actualRawProjectiveFrameTransition K a b J) (actualRawProjectiveFrameTransition_same_dense K a b J hab) x

theorem actualRawProjectiveFrameCut_cocycle (a b c : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J)
    (hbc : originalVFrameDiff b.residual c.residual ⊆ J)
    (hac : originalVFrameDiff a.residual c.residual ⊆ J) :
    (actualRawProjectiveFrameCutTransition K b c J hbc).comp (actualRawProjectiveFrameCutTransition K a b J hab) =
      actualRawProjectiveFrameCutTransition K a c J hac :=
  quotientKernelReadMap_comp (actualRawProjectiveFrameDense K a J) (actualRawProjectiveFrameDense K b J)
    (actualRawProjectiveFrameDense K c J)
    (actualRawProjectiveFrameTransition K a b J) (actualRawProjectiveFrameTransition K b c J)
    (actualRawProjectiveFrameTransition K a c J)
    (actualRawProjectiveFrameTransition_same_dense K a b J hab) (actualRawProjectiveFrameTransition_same_dense K b c J hbc)
    (actualRawProjectiveFrameTransition_same_dense K a c J hac) (actualRawProjectiveFrame_cocycle K a b c J hab hbc)

#print axioms actualRawProjectiveFrameCutTransition_mk
#print axioms actualRawProjectiveFrameCut_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
