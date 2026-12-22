import D5ActualKMSpinPlusWallVWireCoefficients

/-! The original V₂ spin-plus affine leg is contracted to a
single literal Wire surface point over the same spin wall base.
The fixed point is read from the genuine original quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial HROriginalWireBase HROriginalSecondChartOriginalSurface
universe u v
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem actualKMSpinPlusReadSurface_postcomp {R S : Type v} [CommRing R] [CommRing S]
    (f : FirstUProduct K →+* R) (g : R →+* S) (h : f (firstUProdF K) = 0) :
    g.comp (readSurface K f h) =
      readSurface K (g.comp f) ((congrArg (fun z => g z) h).trans (map_zero g)) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, readSurface, Ideal.Quotient.lift_mk]

def actualKMSpinPlusWallWirePointRawRead : FirstUProduct K →+* ActualKMSpinPlusWallBase K :=
  (Polynomial.evalRingHom (0 : ActualKMSpinPlusWallBase K)).comp (actualKMSpinPlusWallVRawWireRead K)

omit [CharZero K] in
theorem actualKMSpinPlusWallWirePointRawRead_kills :
    actualKMSpinPlusWallWirePointRawRead K (firstUProdF K) = 0 :=
  (congrArg (fun z => (Polynomial.evalRingHom (0 : ActualKMSpinPlusWallBase K)) z)
    (actualKMSpinPlusWallVRawWireRead_kills K)).trans (map_zero _)

def actualKMSpinPlusWallWirePointRead : HROriginalWireBase.Surface K →+* ActualKMSpinPlusWallBase K :=
  readSurface K (actualKMSpinPlusWallWirePointRawRead K) (actualKMSpinPlusWallWirePointRawRead_kills K)

omit [CharZero K] in
theorem actualKMSpinPlusWallOriginalVPivotWirePoint :
    (actualKMSpinPlusWallPivotRead K).comp (originalPivotSurfaceScalar K 2) =
      Polynomial.C.comp (actualKMSpinPlusWallWirePointRead K) := by
  let B := ActualKMSpinPlusWallBase K
  let f := actualKMSpinPlusWallVRawWireRead K
  let g : FirstUProduct K →+* Polynomial B := Polynomial.C.comp (actualKMSpinPlusWallWirePointRawRead K)
  have hg : g (firstUProdF K) = 0 :=
    (congrArg (fun x : B => Polynomial.C x) (actualKMSpinPlusWallWirePointRawRead_kills K)).trans (map_zero _)
  have hc (a : FirstUProduct K) (b : B) (h : f a = C b) : f a = g a := by
    change f a = Polynomial.C ((Polynomial.evalRingHom (0 : B)) (f a))
    have he : (Polynomial.evalRingHom (0 : B)) (f a) = b :=
      (congrArg (fun z => (Polynomial.evalRingHom (0 : B)) z) h).trans Polynomial.eval_C
    exact h.trans (congrArg (fun z : B => Polynomial.C z) he).symm
  have hfg : readSurface K f (actualKMSpinPlusWallVRawWireRead_kills K) = readSurface K g hg :=
    readSurface_eq_of_original_coordinates K f g (actualKMSpinPlusWallVRawWireRead_kills K) hg
      (fun a => hc _ _ (actualKMSpinPlusWallVRawWireRead_K K a))
      (hc _ _ (actualKMSpinPlusWallVRawWireRead_X K))
      (hc _ _ (actualKMSpinPlusWallVRawWireRead_Y K))
      (hc _ _ (actualKMSpinPlusWallVRawWireRead_Z K))
      (fun j => hc _ _ (actualKMSpinPlusWallVRawWireRead_root K j))
  exact (actualKMSpinPlusWallVRawToOriginalWire K).symm.trans
    (hfg.trans (actualKMSpinPlusReadSurface_postcomp K (actualKMSpinPlusWallWirePointRawRead K)
      Polynomial.C (actualKMSpinPlusWallWirePointRawRead_kills K)).symm)

#print axioms actualKMSpinPlusWallWirePointRawRead_kills
#print axioms actualKMSpinPlusWallOriginalVPivotWirePoint
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
