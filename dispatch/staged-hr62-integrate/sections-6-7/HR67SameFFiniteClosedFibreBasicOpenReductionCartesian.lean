import HigherReconstruction.HR67SameFFiniteClosedFibreBasicOpenReductionKernel
import D5GeoKMOriginalRawRingPushoutWitness
import HROriginalKMNativeSpecPushout

/-! Reduction on the same original closed fibre commutes with the
literal chosen basic open, as a Cartesian square of actual schemes.
No global reduced fibre is assumed or constructed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U W : X.Opens) (h : W ≤ U)

local instance nativeSameFReductionCartesianChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

def nativeSameFClosedFibreReductionFacePushoutWitness
    (hker : (RingHom.ker (nativeSameFClosedFibreChartReductionRead f U)).map
        (nativeSameFClosedFibreFaceRead f U W h) =
      RingHom.ker (nativeSameFClosedFibreChartReductionRead f W)) :
    OriginalRawPushoutWitness
      (nativeSameFClosedFibreChartReductionRead f U)
      (nativeSameFClosedFibreFaceRead f U W h)
      (nativeSameFReducedClosedFibreFaceRead f U W h)
      (nativeSameFClosedFibreChartReductionRead f W) := by
  let rU := nativeSameFClosedFibreChartReductionRead f U
  let rW := nativeSameFClosedFibreChartReductionRead f W
  let d := nativeSameFClosedFibreFaceRead f U W h
  let qW := Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W)
  let J := (nativeSameFClosedFibreChartIdeal f W).radical
  have kill (T : Type u) [CommRing T]
      (v : NativeSameFReducedClosedFibreChartRing f U →+* T)
      (w : NativeSameFClosedFibreChartRing f W →+* T) (hw : v.comp rU = w.comp d) :
      ∀ x ∈ J, w (qW x) = 0 := by
    have hW : RingHom.ker rW ≤ RingHom.ker w := by
      rw [← hker]
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change d x ∈ RingHom.ker w
      apply RingHom.mem_ker.mpr
      have e : v (rU x) = w (d x) := DFunLike.congr_fun hw x
      rw [← e, RingHom.mem_ker.mp hx, map_zero]
    intro x hx
    have e : qW x ∈ RingHom.ker rW :=
      RingHom.mem_ker.mpr ((nativeSameFClosedFibreChartReductionRead_mk f W x).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx))
    exact RingHom.mem_ker.mp (hW e)
  let desc (T : Type u) [CommRing T]
      (v : NativeSameFReducedClosedFibreChartRing f U →+* T)
      (w : NativeSameFClosedFibreChartRing f W →+* T) (hw : v.comp rU = w.comp d) :
      NativeSameFReducedClosedFibreChartRing f W →+* T :=
    Ideal.Quotient.lift J (w.comp qW) (kill T v w hw)
  refine
    { square := nativeSameFReducedClosedFibreFaceRead_reduction_square f U W h
      desc := desc
      desc_left := ?_
      desc_right := ?_
      desc_unique := ?_ }
  · intro T _ v w hw
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change desc T v w hw (nativeSameFReducedClosedFibreFaceRead f U W h (Ideal.Quotient.mk _ x)) =
      v (Ideal.Quotient.mk _ x)
    rw [nativeSameFReducedClosedFibreFaceRead_mk]
    exact (DFunLike.congr_fun hw (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U) x)).symm
  · intro T _ v w hw
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  · intro T _ v w hw k _ hr
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hr (qW x)

omit U W h in
theorem nativeSameFFiniteClosedFibreBasicOpenReduction_isPullback [CompactSpace X]
    (i : Fin (nativeSameFFiniteAffineSize X)) (a : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let U := j.opensRange
    let W := nativeActualChartBasicOpen j a
    let h := nativeActualChartBasicOpen_le j a
    IsPullback
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)))
      (Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W h)))
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)))
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U))) := by
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let U := j.opensRange
  let W := nativeActualChartBasicOpen j a
  let h : W ≤ U := nativeActualChartBasicOpen_le j a
  exact nativeSpec_of_ring_pushout
    (nativeSameFClosedFibreReductionFacePushoutWitness f U W h
      (nativeSameFFiniteClosedFibreBasicOpenReduction_map_ker f i a)).isPushout

#print axioms nativeSameFClosedFibreReductionFacePushoutWitness
#print axioms nativeSameFFiniteClosedFibreBasicOpenReduction_isPullback
end HigherReconstruction.D5ActualAffine
end
