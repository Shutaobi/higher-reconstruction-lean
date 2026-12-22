import HigherReconstruction.HR67SameFVdBOriginalLocalCartierEquation
import HigherReconstruction.HR67SameFFiniteReducedClosedFibreBasicOpen
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Nonzero witness on the same original principal window. If its
marked affine-line lift is defined and the window has a reduced point
(the one over the original y suffices), that lift also has a point over
the generic point of the actual affine line. This point is in D(lineX);
it is not the marked point where lineX vanishes. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance originalMarkedWitnessChartRing (U : X.Opens) : CommRing (chartRing U) :=
  CommRingCat.commRing (X.presheaf.obj (op U))

theorem nativeSameFVdBOriginalPrincipalWindow_nonzeroWitness
    (a : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X a) :
    let j := nativeSameFFiniteAffineOldIncl X a
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
    let W := nativeActualChartBasicOpen j b
    let hW := nativeActualChartBasicOpen_le j b
    ∀ (H : Set.range (nativeSameFVdBLocalReducedLineMap f a W hW e).base ⊆
        Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base)
      (_w : Spec (nativeSameFVdBLocalReducedChartRing f W)),
      ∃ x : Spec (nativeSameFVdBLocalReducedChartRing f W),
        x ∈ (nativeSameFVdBLocalLineProjection f a W hW e H ⁻¹ᵁ
          (lineAffine (NativeSameFClosedResidueRing R)).basicOpen (nativeSameFVdBLeftLineParameter R)) := by
  dsimp only
  intro H w
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  let U := nativeSameFFiniteAffineOpen X a
  let W := nativeActualChartBasicOpen j b
  let hW := nativeActualChartBasicOpen_le j b
  let B := NativeSameFReducedClosedFibreChartRing f U
  let C := NativeSameFReducedClosedFibreChartRing f W
  let κ := NativeSameFClosedResidueRing R
  letI : IsDomain κ := inferInstanceAs (IsDomain (IsLocalRing.ResidueField R))
  let P := LineAffineRing κ
  let dQ : B →+* C := nativeSameFReducedClosedFibreFaceRead f U W hW
  letI : Algebra B C := dQ.toAlgebra
  let b₀ : B := nativeSameFReducedClosedFibreQuotient f U ((nativeActualChartRingIso j).inv b)
  letI : IsLocalization.Away b₀ C := nativeSameFFiniteReducedClosedFibreBasicOpen_localizes f a b
  let d := Spec.map (CommRingCat.ofHom dQ)
  let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let K := c ≫ e.hom
  let j₀ := lineInclude κ false
  letI : IsOpenImmersion c := nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f a
  letI : IsOpenImmersion K := inferInstanceAs (IsOpenImmersion (c ≫ e.hom))
  letI : IsOpenImmersion j₀ := lineInclude_isOpen _ _
  let p := nativeSameFVdBLocalLineProjection f a W hW e H
  have hfac : p ≫ j₀ = d ≫ K := nativeSameFVdBLocalLineProjection_comp f a W hW e H
  have hRange : Set.range d.base = (PrimeSpectrum.basicOpen b₀ : Set (PrimeSpectrum B)) := by
    change Set.range (PrimeSpectrum.comap dQ) = _
    exact PrimeSpectrum.localization_away_comap_range C b₀
  let S : Set (markedP1 κ) := K.base '' (PrimeSpectrum.basicOpen b₀ : Set (PrimeSpectrum B))
  have hS : IsOpen S := K.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen b₀).isOpen
  have hImg : Set.range (p ≫ j₀).base = S := by
    rw [hfac]
    ext z
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨d.base v, ?_, ?_⟩
      · rw [← hRange]
        exact ⟨v, rfl⟩
      · rw [Scheme.comp_base_apply] at hv
        exact hv
    · rintro ⟨u, hu, rfl⟩
      rw [← hRange] at hu
      obtain ⟨v, hv⟩ := hu
      refine ⟨v, ?_⟩
      rw [Scheme.comp_base_apply, hv]
  have hPre : Set.range p.base = j₀.base ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      change j₀.base (p.base v) ∈ S
      rw [← Scheme.comp_base_apply, ← hImg]
      exact ⟨v, rfl⟩
    · intro hz
      have h : j₀.base z ∈ Set.range (p ≫ j₀).base := by
        rw [hImg]
        exact hz
      obtain ⟨v, hv⟩ := h
      rw [Scheme.comp_base_apply] at hv
      exact ⟨v, j₀.isOpenEmbedding.injective hv⟩
  have hOpen : IsOpen (Set.range p.base) := by
    rw [hPre]
    exact hS.preimage j₀.base.hom.continuous
  let u : PrimeSpectrum P := p.base w
  have hu : u ∈ Set.range p.base := ⟨w, rfl⟩
  obtain ⟨_, ⟨r, rfl⟩, hr, hrSub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := P)).isOpen_iff.mp hOpen u hu
  have hr₀ : r ≠ 0 := by
    intro h
    subst r
    exact (PrimeSpectrum.mem_basicOpen (0 : P) u).mp hr u.asIdeal.zero_mem
  let η : PrimeSpectrum P := ⟨⊥, Ideal.bot_prime⟩
  have hη : η ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum P)) :=
    (PrimeSpectrum.mem_basicOpen r η).mpr (fun h => hr₀ ((Submodule.mem_bot P).mp h))
  obtain ⟨x, hx⟩ := hrSub hη
  refine ⟨x, ?_⟩
  change p.base x ∈ (lineAffine κ).basicOpen (nativeSameFVdBLeftLineParameter R)
  rw [hx]
  change η ∈ (Spec (CommRingCat.of P)).basicOpen
    ((Scheme.ΓSpecIso (CommRingCat.of P)).inv (lineX κ))
  have hbasis :
      (Spec (CommRingCat.of P)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of P)).inv (lineX κ)) =
        PrimeSpectrum.basicOpen (lineX κ) :=
    AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of P) (lineX κ)
  have ht : lineX κ ≠ 0 := MvPolynomial.X_ne_zero ()
  have hpt : η ∈ PrimeSpectrum.basicOpen (lineX κ) :=
    (PrimeSpectrum.mem_basicOpen (lineX κ) η).mpr (fun h => ht ((Submodule.mem_bot P).mp h))
  exact hbasis.symm ▸ hpt

#print axioms nativeSameFVdBOriginalPrincipalWindow_nonzeroWitness
end HigherReconstruction.D5ActualAffine
end
