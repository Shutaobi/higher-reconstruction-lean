import HigherReconstruction.HR67SameFReducedClosedFibreFaceLocalization
import D5GeoKMOriginalRawRingPushoutWitness
import HROriginalKMNativeSpecPushout

/-! The scheme-theoretic intersection of a principal zero locus on the
actual original affine window W with its actual reduced closed fibre.
The left quotient is by the image of the same z under the checked
radical quotient. This is not a global Cartier divisor, and no claim
about the zero locus on the non-reduced fibre is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens)

local instance sameFCartierCutChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

abbrev nativeSameFCartierWindowCutIdeal (z : chartRing W) : Ideal (chartRing W) :=
  Ideal.span {z}

abbrev nativeSameFCartierWindowReducedCutIdeal (z : chartRing W) :
    Ideal (NativeSameFReducedClosedFibreChartRing f W) :=
  Ideal.span {nativeSameFReducedClosedFibreQuotient f W z}

def nativeSameFCartierWindowCutToReduced (z : chartRing W) :
    ((chartRing W : Type u) ⧸ nativeSameFCartierWindowCutIdeal W z) →+*
      (NativeSameFReducedClosedFibreChartRing f W ⧸
        nativeSameFCartierWindowReducedCutIdeal f W z) := by
  let F := (Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)).comp
    (nativeSameFReducedClosedFibreQuotient f W)
  have hz : z ∈ RingHom.ker F := by
    apply RingHom.mem_ker.mpr
    change Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)
      (nativeSameFReducedClosedFibreQuotient f W z) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hJ : nativeSameFCartierWindowCutIdeal W z ≤ RingHom.ker F :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  exact Ideal.Quotient.lift (nativeSameFCartierWindowCutIdeal W z) F
    (fun x hx => RingHom.mem_ker.mp (hJ hx))

def nativeSameFCartierWindowReducedCutPushout (z : chartRing W) :
    OriginalRawPushoutWitness
      (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z))
      (nativeSameFReducedClosedFibreQuotient f W)
      (nativeSameFCartierWindowCutToReduced f W z)
      (Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)) := by
  let A := chartRing W
  let B := NativeSameFReducedClosedFibreChartRing f W
  let J := nativeSameFCartierWindowCutIdeal W z
  let K := nativeSameFCartierWindowReducedCutIdeal f W z
  let q : A →+* B := nativeSameFReducedClosedFibreQuotient f W
  let mz := Ideal.Quotient.mk J
  let mr := Ideal.Quotient.mk K
  let c := nativeSameFCartierWindowCutToReduced f W z
  have hz : mz z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  let desc (T : Type u) [CommRing T] (v : (A ⧸ J) →+* T) (w : B →+* T)
      (h : v.comp mz = w.comp q) : (B ⧸ K) →+* T := by
    have hf : q z ∈ RingHom.ker w := by
      apply RingHom.mem_ker.mpr
      calc
        w (q z) = v (mz z) := (DFunLike.congr_fun h z).symm
        _ = 0 := (congrArg (fun x => v x) hz).trans (map_zero v)
    have hK : K ≤ RingHom.ker w := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
    exact Ideal.Quotient.lift K w (fun x hx => RingHom.mem_ker.mp (hK hx))
  change OriginalRawPushoutWitness mz q c mr
  refine
    { square := RingHom.ext fun _ => rfl
      desc := desc
      desc_left := ?_
      desc_right := by
        intro T _ a b h
        exact RingHom.ext fun _ => rfl
      desc_unique := ?_ }
  · intro T _ v w h
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change desc T v w h (mr (q x)) = v (mz x)
    exact (DFunLike.congr_fun h x).symm
  · intro T _ v w h g _ hr
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun hr x

theorem nativeSameFCartierWindow_reducedCut_isPullback (z : chartRing W) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z))))
      (Spec.map (CommRingCat.ofHom (nativeSameFCartierWindowCutToReduced f W z)))
      (Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreQuotient f W)))
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z)))) :=
  nativeSpec_of_ring_pushout (nativeSameFCartierWindowReducedCutPushout f W z).isPushout

#print axioms nativeSameFCartierWindowCutToReduced
#print axioms nativeSameFCartierWindowReducedCutPushout
#print axioms nativeSameFCartierWindow_reducedCut_isPullback
end HigherReconstruction.D5ActualAffine
end
