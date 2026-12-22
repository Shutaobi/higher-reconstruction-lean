import D5GeoKMAdjacent34ResidualOverlap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
Local restriction at the original K–M chart coordinates. Frozen §8 uses
the marked resolution X_c (V60_EXACT_MANUSCRIPT_CALLS.md L3,L16); V76 L2
records the given ordered End charts, not the two geometric comparisons.

Unrealized same-X_c interface (no new Lean premises below):
  Uᵣ : X_c.Opens, hᵣ : IsAffineOpen Uᵣ,
  eᵣ : Γ(X_c,Uᵣ) ≅ CommRingCat.of Aᵣ,
  Wᵣₛ := Uᵣ ⊓ Uₛ, hᵣₛ : IsAffineOpen Wᵣₛ,
  eᵣₛ : Γ(X_c,Wᵣₛ) ≅ CommRingCat.of Bᵣₛ.
For k ∈ {r,s}, prove eₖ.hom ≫ CommRingCat.ofHom ρₖ =
X_c.presheaf.map (homOfLE (show Wᵣₛ ≤ Uₖ from ...)).op ≫ eᵣₛ.hom.
Then IsAffineOpen.map_fromSpec compares the actual open immersions
Spec.map eₖ.hom ≫ hₖ.fromSpec.

For 34 use B₃₄ = ThirdNextOpen, ρ₃ = two34Open and
ρ₄ = adjacent34ReverseHom.comp three34Open. For 45 the intended
B₄₅ = FifthPreviousOpen and ρ₄ = adjacent45ForwardHom.comp a45Open4,
ρ₅ = a45Open5. This leaf neither imports nor attests compilation of A45.
These must be the original ratios p₄=v₃/u₃, q₄=u₄/v₄, p₅=v₄/u₄ in
Katz–Morrison §4, printed pp.20,22, on the two specified pullbacks.
The theorem below is solely the literal A34 affine restriction; P_v
is not inverted and no identification with an open of X_c is claimed.
-/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

theorem actual_a34_next_restriction :
    (Spec.map (CommRingCat.ofHom (adjacent34ReverseHom c i))) ⁻¹ᵁ
      (PrimeSpectrum.basicOpen (three34Open c i (fourthPivotQ c i))) =
        PrimeSpectrum.basicOpen (two34Coeff c i (headFactor c i 3)) := by
  change TopologicalSpace.Opens.comap (PrimeSpectrum.comap (adjacent34ReverseHom c i))
    (PrimeSpectrum.basicOpen (three34Open c i (fourthPivotQ c i))) = _
  have hu : two34Open c i (thirdPivotQ c i) * two34Inv c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := ThirdNextOpen c i) (thirdPivotQ c i)
  have htop : PrimeSpectrum.basicOpen (two34Open c i (thirdPivotQ c i)) = ⊤ := by
    apply top_unique
    calc
      ⊤ = PrimeSpectrum.basicOpen (1 : ThirdNextOpen c i) :=
        PrimeSpectrum.basicOpen_one.symm
      _ = PrimeSpectrum.basicOpen (two34Open c i (thirdPivotQ c i)) ⊓
          PrimeSpectrum.basicOpen (two34Inv c i) := by
        rw [← PrimeSpectrum.basicOpen_mul, hu]
      _ ≤ _ := inf_le_left
  rw [PrimeSpectrum.comap_basicOpen, (actual_adjacent34_coordinates c i).2.2.2,
    PrimeSpectrum.basicOpen_mul, htop, inf_top_eq]

#print axioms actual_a34_next_restriction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
