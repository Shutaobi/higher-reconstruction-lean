import Mathlib.AlgebraicGeometry.Gluing
import HigherReconstruction.D5GeoPrimeChains

/-! A strict specialization chain survives restriction to a true open chart
containing its last point. This identifies the no-two-chain dimension bound
on the actual scheme with the bound proved on its affine cover. -/
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOpenCoverDimension
universe u v

def NoTwoStrictSpecializations (X : Scheme.{u}) : Prop :=
  ∀ x y z : X, x ⤳ y → y ⤳ z → x ≠ y → y ≠ z → False

private theorem originalOpenImmersion_reflect_specializes {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] {x y : X} (h : f.base x ⤳ f.base y) :
    x ⤳ y := by
  apply specializes_iff_forall_open.mpr
  intro U hU hy
  have himage : IsOpen (f.base '' U) := f.isOpenEmbedding.isOpenMap U hU
  obtain ⟨z, hz, hzx⟩ := h.mem_open himage ⟨y, hy, rfl⟩
  exact (f.isOpenEmbedding.injective hzx) ▸ hz

theorem noTwoStrictSpecializations_of_openCover {X : Scheme.{u}} (C : Scheme.OpenCover.{v} X)
    (H : ∀ a, NoTwoStrictSpecializations (C.X a)) : NoTwoStrictSpecializations X := by
  intro x y z hxy hyz hne₁ hne₂
  obtain ⟨a, z₀, hz⟩ := C.exists_eq z
  let f := C.f a
  letI : IsOpenImmersion f := C.map_prop a
  have hr := f.isOpenEmbedding.isOpen_range
  have hz' : z ∈ Set.range f.base := ⟨z₀, hz⟩
  have hy' := hyz.mem_open hr hz'
  have hx' := hxy.mem_open hr hy'
  obtain ⟨x₀, hx⟩ := hx'
  obtain ⟨y₀, hy⟩ := hy'
  have hz'' : f.base z₀ = z := hz
  apply H a x₀ y₀ z₀
  · apply originalOpenImmersion_reflect_specializes f
    rw [hx, hy]
    exact hxy
  · apply originalOpenImmersion_reflect_specializes f
    rw [hy, hz'']
    exact hyz
  · intro e
    exact hne₁ (hx.symm.trans ((congrArg (fun t : C.X a => f.base t) e).trans hy))
  · intro e
    exact hne₂ (hy.symm.trans ((congrArg (fun t : C.X a => f.base t) e).trans hz''))

theorem noTwoStrictSpecializations_of_affine {R : Type u} [CommRing R]
    (H : ∀ p : Ideal R, p.IsPrime → ¬ Height.Two (⊥ : Ideal R) p) :
    NoTwoStrictSpecializations (Spec (CommRingCat.of R)) := by
  change ∀ x y z : PrimeSpectrum R, x ⤳ y → y ⤳ z → x ≠ y → y ≠ z → False
  intro x y z hxy hyz hne₁ hne₂
  have h₁ : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal x y).mpr
    (lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes x y).mpr hxy) hne₁)
  have h₂ : y.asIdeal < z.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal y z).mpr
    (lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes y z).mpr hyz) hne₂)
  exact H z.asIdeal z.isPrime ⟨y.asIdeal, y.isPrime, h₂, x.asIdeal, x.isPrime, bot_le, h₁⟩

#print axioms noTwoStrictSpecializations_of_openCover
#print axioms noTwoStrictSpecializations_of_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOpenCoverDimension
