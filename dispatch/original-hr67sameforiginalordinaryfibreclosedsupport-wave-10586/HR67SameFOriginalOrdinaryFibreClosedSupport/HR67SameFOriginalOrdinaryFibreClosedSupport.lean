import HigherReconstruction.HR67SameFOriginalClosedFibreAtlas
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The literal original ordinary closed fibre detects closed subsets
of the original source if f is topologically closed. In particular the
closed subset selected by the global Cartier argument is contained
in its original window as soon as its ordinary closed-fibre support
is. This neither constructs a schematic closure nor assumes that
the ordinary fibre is reduced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u

theorem nativeSameFOriginalClosedPoint_range_singleton
    (R : CommRingCat.{u}) [IsLocalRing R] :
    Set.range (nativeSameFOriginalClosedPoint R).base =
      ({IsLocalRing.closedPoint R} : Set (Spec R)) := by
  let m := IsLocalRing.maximalIdeal R
  let q := Ideal.Quotient.mk m
  change Set.range (PrimeSpectrum.comap q) = ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R))
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q = m := Ideal.mk_ker
  rw [PrimeSpectrum.range_comap_of_surjective _ q hq, hker]
  ext x
  change m ≤ x.asIdeal ↔ x = IsLocalRing.closedPoint R
  constructor
  · intro hx
    apply PrimeSpectrum.ext
    exact le_antisymm (IsLocalRing.le_maximalIdeal x.2.ne_top) hx
  · rintro rfl
    exact le_rfl

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance sameFProperSupportChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFOriginalClosedFibre_toX_range_closedPoint :
    Set.range (nativeSameFOriginalClosedFibre_toX f).base =
      f.base ⁻¹' ({IsLocalRing.closedPoint R} : Set (Spec R)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change f.base ((nativeSameFOriginalClosedFibre_toX f).base y) ∈
      ({IsLocalRing.closedPoint R} : Set (Spec R))
    rw [← Scheme.comp_base_apply, (nativeSameFOriginalClosedFibre_isPullback f).w,
      Scheme.comp_base_apply, ← nativeSameFOriginalClosedPoint_range_singleton]
    exact ⟨(nativeSameFOriginalClosedFibre_toResidue f).base y, rfl⟩
  · intro hx
    have hx' : f.base x = IsLocalRing.closedPoint R := Set.mem_singleton_iff.mp hx
    obtain ⟨i, v, hv⟩ := (nativeSameFFiniteGammaAffineCover X).exists_eq x
    let U := nativeSameFFiniteAffineOpen X i
    let A := Γ(X, U)
    let I : Ideal A := nativeSameFClosedFibreChartIdeal f U
    let q := Ideal.Quotient.mk I
    let s : R →+* A := nativeSameFClosedFibreChartScalar f U
    let g : Spec A ⟶ X := (nativeSameFFiniteGammaAffineCover X).f i
    have hmap : g ≫ f = Spec.map (CommRingCat.ofHom s) :=
      nativeSameFFiniteGammaAffineCover_toBase X f i
    have hvc : (Spec.map (CommRingCat.ofHom s)).base v = IsLocalRing.closedPoint R := by
      rw [← hmap, Scheme.comp_base_apply]
      have hvg : g.base v = x := hv
      rw [hvg]
      exact hx'
    have hI : I ≤ (show PrimeSpectrum A from v).asIdeal := by
      apply Ideal.map_le_iff_le_comap.mpr
      have hs : Ideal.comap s (show PrimeSpectrum A from v).asIdeal =
          IsLocalRing.maximalIdeal R :=
        congrArg (fun p : PrimeSpectrum R => p.asIdeal) hvc
      exact hs.symm.le
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hker : RingHom.ker q = I := Ideal.mk_ker
    have hRange : Set.range (PrimeSpectrum.comap q) = PrimeSpectrum.zeroLocus (I : Set A) := by
      rw [PrimeSpectrum.range_comap_of_surjective _ q hq, hker]
    have hv' : v ∈ Set.range (PrimeSpectrum.comap q) := by
      rw [hRange]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hI
    obtain ⟨w, hw⟩ := hv'
    let D := nativeSameFOriginalClosedFibreAtlasData f
    refine ⟨(nativeBaseChangeChartIncl D i).base w, ?_⟩
    rw [← Scheme.comp_base_apply, nativeBaseChangeToOld_reads D i, Scheme.comp_base_apply]
    change g.base (PrimeSpectrum.comap q w) = x
    rw [hw]
    exact hv

theorem nativeSameFOriginalClosedFibre_meets_nonempty_closed
    (hclosed : IsClosedMap f.base) {D : Set X} (hD : IsClosed D) (hne : D.Nonempty) :
    ∃ y : nativeSameFOriginalClosedFibre f, (nativeSameFOriginalClosedFibre_toX f).base y ∈ D := by
  have hZ : IsClosed (f.base '' D) := hclosed _ hD
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus (f.base '' D)).mp hZ
  obtain ⟨x, hx⟩ := hne
  have hx' : f.base x ∈ f.base '' D := ⟨x, hx, rfl⟩
  rw [hS] at hx'
  have hp : IsLocalRing.closedPoint R ∈ f.base '' D := by
    rw [hS]
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    exact ((PrimeSpectrum.mem_zeroLocus _ _).mp hx').trans
      (IsLocalRing.le_maximalIdeal (show (f.base x).asIdeal ≠ ⊤ from (f.base x).2.ne_top))
  obtain ⟨v, hv, hvp⟩ := hp
  have hRange : v ∈ Set.range (nativeSameFOriginalClosedFibre_toX f).base := by
    rw [nativeSameFOriginalClosedFibre_toX_range_closedPoint f]
    exact Set.mem_singleton_iff.mpr hvp
  obtain ⟨y, rfl⟩ := hRange
  exact ⟨y, hv⟩

theorem nativeSameFOriginalClosedSubset_le_window_of_fibre_support
    (hclosed : IsClosedMap f.base) (D : Set X) (hD : IsClosed D) (W : X.Opens)
    (hW : ∀ y : nativeSameFOriginalClosedFibre f,
      (nativeSameFOriginalClosedFibre_toX f).base y ∈ D →
      (nativeSameFOriginalClosedFibre_toX f).base y ∈ W) :
    D ⊆ (W : Set X) := by
  intro x hx
  by_contra hxW
  obtain ⟨y, hy⟩ := nativeSameFOriginalClosedFibre_meets_nonempty_closed f hclosed
    (hD.inter W.isOpen.isClosed_compl) ⟨x, hx, hxW⟩
  exact hy.2 (hW y hy.1)

#print axioms nativeSameFOriginalClosedPoint_range_singleton
#print axioms nativeSameFOriginalClosedFibre_toX_range_closedPoint
#print axioms nativeSameFOriginalClosedFibre_meets_nonempty_closed
#print axioms nativeSameFOriginalClosedSubset_le_window_of_fibre_support
end HigherReconstruction.D5ActualAffine
end
