import HigherReconstruction.HR67SameFOriginalPrincipalFaceSquare
import HigherReconstruction.HR67SameFOriginalPrincipalChartLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-! The old face restriction after the original base cut is exactly
the map of the two actual localizations. On the uncut source the two
arrows agree by the original restriction square. Localization
uniqueness identifies them on all fractions without changing the
chart, denominator, or structure sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A B : CommRingCat.{u}}

def nativeSameFOriginalPrincipalFaceAwayMap
    (f : X ⟶ Spec R) (j : Spec A ⟶ X) (k : Spec B ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k] (h : k.opensRange ≤ j.opensRange) (a : R) :
    Γ(X, nativeSameFPrincipalChartOpen f j.opensRange a) →+*
      Γ(X, nativeSameFPrincipalChartOpen f k.opensRange a) := by
  let U := j.opensRange
  let V := k.opensRange
  let U' := nativeSameFPrincipalChartOpen f U a
  let V' := nativeSameFPrincipalChartOpen f V a
  let p : Γ(X, U) ⟶ Γ(X, U') := X.presheaf.map (homOfLE (inf_le_left : U' ≤ U)).op
  let q : Γ(X, V) ⟶ Γ(X, V') := X.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op
  let ρ : Γ(X, U) ⟶ Γ(X, V) := X.presheaf.map (homOfLE h).op
  let b : Γ(X, U) := (nativeSameFOpenChartScalarCat f U).hom a
  letI : Algebra Γ(X, U) Γ(X, U') := p.hom.toAlgebra
  letI : Algebra Γ(X, V) Γ(X, V') := q.hom.toAlgebra
  letI : IsLocalization.Away b Γ(X, U') := nativeSameFOriginalPrincipalChart_localizes f j a
  have hden : ρ.hom b = (nativeSameFOpenChartScalarCat f V).hom a :=
    nativeSameFOriginalPrincipalFace_denominator f U V h a
  letI : IsLocalization.Away (ρ.hom b) Γ(X, V') := by
    rw [hden]
    exact nativeSameFOriginalPrincipalChart_localizes f k a
  exact IsLocalization.Away.map Γ(X, U') Γ(X, V') ρ.hom b

theorem nativeSameFOriginalPrincipalFace_eq_awayMap
    (f : X ⟶ Spec R) (j : Spec A ⟶ X) (k : Spec B ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k] (h : k.opensRange ≤ j.opensRange) (a : R) :
    let U' := nativeSameFPrincipalChartOpen f j.opensRange a
    let V' := nativeSameFPrincipalChartOpen f k.opensRange a
    (X.presheaf.map (homOfLE (inf_le_inf h le_rfl : V' ≤ U')).op).hom =
      nativeSameFOriginalPrincipalFaceAwayMap f j k h a := by
  let U := j.opensRange
  let V := k.opensRange
  let U' := nativeSameFPrincipalChartOpen f U a
  let V' := nativeSameFPrincipalChartOpen f V a
  let p : Γ(X, U) ⟶ Γ(X, U') := X.presheaf.map (homOfLE (inf_le_left : U' ≤ U)).op
  let q : Γ(X, V) ⟶ Γ(X, V') := X.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op
  let ρ : Γ(X, U) ⟶ Γ(X, V) := X.presheaf.map (homOfLE h).op
  let m : Γ(X, U') ⟶ Γ(X, V') := X.presheaf.map (homOfLE (inf_le_inf h le_rfl : V' ≤ U')).op
  let b : Γ(X, U) := (nativeSameFOpenChartScalarCat f U).hom a
  letI : Algebra Γ(X, U) Γ(X, U') := p.hom.toAlgebra
  letI : Algebra Γ(X, V) Γ(X, V') := q.hom.toAlgebra
  letI : IsLocalization.Away b Γ(X, U') := nativeSameFOriginalPrincipalChart_localizes f j a
  have hden : ρ.hom b = (nativeSameFOpenChartScalarCat f V).hom a :=
    nativeSameFOriginalPrincipalFace_denominator f U V h a
  letI : IsLocalization.Away (ρ.hom b) Γ(X, V') := by
    rw [hden]
    exact nativeSameFOriginalPrincipalChart_localizes f k a
  change m.hom = IsLocalization.Away.map Γ(X, U') Γ(X, V') ρ.hom b
  apply IsLocalization.ringHom_ext (Submonoid.powers b)
  rw [IsLocalization.Away.map, IsLocalization.map_comp]
  have hs : p ≫ m = ρ ≫ q := nativeSameFOriginalPrincipalFace_square f U V h a
  exact congrArg (fun u : Γ(X, U) ⟶ Γ(X, V') => u.hom) hs

#print axioms nativeSameFOriginalPrincipalFaceAwayMap
#print axioms nativeSameFOriginalPrincipalFace_eq_awayMap
end HigherReconstruction.D5ActualAffine
end
