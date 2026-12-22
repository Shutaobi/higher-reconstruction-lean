import HigherReconstruction.HR67SameFVdBOriginalCartierWindowReducedCut

/-! Scheme-theoretic intersection of the same V(z) with the ordinary
closed fibre on the same chart W. Both arrows are the literal quotient
maps from A/mA and A/(z) to A/(mA+(z)); no radical is taken. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeSpecPushout
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens)

local instance sameFOrdinaryCutChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

abbrev nativeSameFCartierWindowOrdinaryCutIdeal (z : chartRing W) : Ideal (chartRing W) :=
  nativeSameFClosedFibreChartIdeal f W ⊔ nativeSameFCartierWindowCutIdeal W z

def nativeSameFCartierWindowLocalCutToOrdinary (z : chartRing W) :
    ((chartRing W : Type u) ⧸ nativeSameFCartierWindowCutIdeal W z) →+*
      ((chartRing W : Type u) ⧸ nativeSameFCartierWindowOrdinaryCutIdeal f W z) :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk (nativeSameFCartierWindowOrdinaryCutIdeal f W z))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (le_sup_right hx))

def nativeSameFCartierWindowFibreToOrdinary (z : chartRing W) :
    NativeSameFClosedFibreChartRing f W →+*
      ((chartRing W : Type u) ⧸ nativeSameFCartierWindowOrdinaryCutIdeal f W z) :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk (nativeSameFCartierWindowOrdinaryCutIdeal f W z))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (le_sup_left hx))

def nativeSameFCartierWindowOrdinaryCutPushout (z : chartRing W) :
    OriginalRawPushoutWitness (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z))
      (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W))
      (nativeSameFCartierWindowLocalCutToOrdinary f W z)
      (nativeSameFCartierWindowFibreToOrdinary f W z) := by
  let A : Type u := chartRing W
  let I : Ideal A := nativeSameFClosedFibreChartIdeal f W
  let J : Ideal A := nativeSameFCartierWindowCutIdeal W z
  let mI := Ideal.Quotient.mk I
  let mJ := Ideal.Quotient.mk J
  let q := Ideal.Quotient.mk (I ⊔ J)
  let vq := nativeSameFCartierWindowLocalCutToOrdinary f W z
  let wq := nativeSameFCartierWindowFibreToOrdinary f W z
  let desc (T : Type u) [CommRing T] (v : (A ⧸ J) →+* T) (w : (A ⧸ I) →+* T)
      (h : v.comp mJ = w.comp mI) : (A ⧸ (I ⊔ J)) →+* T := by
    let g := v.comp mJ
    have hI : I ≤ RingHom.ker g := by
      intro x hx
      have hx₀ : mI x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      apply RingHom.mem_ker.mpr
      change v (mJ x) = 0
      exact (DFunLike.congr_fun h x).trans (by rw [hx₀, map_zero])
    have hJ : J ≤ RingHom.ker g := by
      intro x hx
      have hx₀ : mJ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      apply RingHom.mem_ker.mpr
      change v (mJ x) = 0
      rw [hx₀, map_zero]
    exact Ideal.Quotient.lift (I ⊔ J) g
      (fun x hx => RingHom.mem_ker.mp ((sup_le hI hJ) hx))
  change OriginalRawPushoutWitness mJ mI vq wq
  refine { square := RingHom.ext fun _ => rfl, desc := desc,
    desc_left := ?_, desc_right := ?_, desc_unique := ?_ }
  · intro T _ v w h
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change desc T v w h (q x) = v (mJ x)
    rfl
  · intro T _ v w h
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change desc T v w h (q x) = w (mI x)
    exact DFunLike.congr_fun h x
  · intro T _ v w h g hl _
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change g (q x) = desc T v w h (q x)
    exact DFunLike.congr_fun hl (mJ x)

theorem nativeSameFCartierWindow_ordinaryCut_isPullback (z : chartRing W) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (nativeSameFCartierWindowFibreToOrdinary f W z)))
      (Spec.map (CommRingCat.ofHom (nativeSameFCartierWindowLocalCutToOrdinary f W z)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z)))) :=
  nativeSpec_of_ring_pushout (nativeSameFCartierWindowOrdinaryCutPushout f W z).isPushout

#print axioms nativeSameFCartierWindowLocalCutToOrdinary
#print axioms nativeSameFCartierWindowFibreToOrdinary
#print axioms nativeSameFCartierWindowOrdinaryCutPushout
#print axioms nativeSameFCartierWindow_ordinaryCut_isPullback
end HigherReconstruction.D5ActualAffine
end
