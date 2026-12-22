import HigherReconstruction.HR67SameFClosedFibreAffineChartReduction
import HigherReconstruction.HR67SameFOriginalOpenChartToBase
import D5GeoKMOriginalRawRingPushoutWitness
import HROriginalKMNativeSpecPushout

/-! The ordinary closed fibre on a genuine affine chart of the same f.
The candidate is the literal A/(m A) from the closed-point chart,
not its radical quotient. The ring universal property gives the
native scheme universal property for arbitrary test schemes. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U : X.Opens)

local instance nativeSameFClosedFibreCartesianChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

def nativeSameFClosedFibreChartRingPushoutWitness :
    OriginalRawPushoutWitness
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))
      (nativeSameFClosedFibreChartScalar f U)
      (nativeSameFClosedFibreChartResidueRead f U)
      (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)) := by
  let m := IsLocalRing.maximalIdeal R
  let a := nativeSameFClosedFibreChartScalar f U
  let J := nativeSameFClosedFibreChartIdeal f U
  let p := nativeSameFClosedFibreChartResidueRead f U
  have kill (T : Type u) [CommRing T] (v : (R ⧸ m) →+* T) (w : chartRing U →+* T)
      (h : v.comp (Ideal.Quotient.mk m) = w.comp a) :
      ∀ x ∈ J, w x = 0 := by
    have hJ : J ≤ RingHom.ker w := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change a r ∈ RingHom.ker w
      apply RingHom.mem_ker.mpr
      have eq : v (Ideal.Quotient.mk m r) = w (a r) := DFunLike.congr_fun h r
      rw [← eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    intro x hx
    exact RingHom.mem_ker.mp (hJ hx)
  let d (T : Type u) [CommRing T] (v : (R ⧸ m) →+* T) (w : chartRing U →+* T)
      (h : v.comp (Ideal.Quotient.mk m) = w.comp a) : (chartRing U ⧸ J) →+* T :=
    Ideal.Quotient.lift J w (kill T v w h)
  refine
    { square := RingHom.ext fun _ => rfl
      desc := d
      desc_left := ?_
      desc_right := ?_
      desc_unique := ?_ }
  · intro T _ v w h
    apply RingHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change d T v w h (p (Ideal.Quotient.mk m r)) = v (Ideal.Quotient.mk m r)
    exact (DFunLike.congr_fun h r).symm
  · intro T _ v w h
    apply RingHom.ext
    intro z
    rfl
  · intro T _ v w h k _ hr
    apply RingHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hr r

theorem nativeSameFClosedFibreChart_isPullback (e : Spec A ≅ (U : Scheme)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U))))
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartResidueRead f U)))
      (nativeSameFOpenSpecGammaIncl U e ≫ f)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))) := by
  rw [nativeSameFOpenSpecGammaIncl_toBase]
  exact nativeSpec_of_ring_pushout (nativeSameFClosedFibreChartRingPushoutWitness f U).isPushout

#print axioms nativeSameFClosedFibreChartRingPushoutWitness
#print axioms nativeSameFClosedFibreChart_isPullback
end HigherReconstruction.D5ActualAffine
end
