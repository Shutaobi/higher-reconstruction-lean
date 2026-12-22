import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization
import Mathlib.Algebra.Module.Projective

/-! In the actual bounded-coherent derived localization, define perfect
objects as the replete image of bounded finite projective complexes.
Finity is already part of BoundedCoh. No assumption about a comparison
with another singularity model occurs in the definition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Quasi)
universe u
variable {R : Type u} [CommRing R]

def NativeBoundedProjective31 (P : BoundedCoh R) : Prop :=
  ∀ i : ℤ, Module.Projective R (P.cochain.X i)

def FirstDerivedPerfect31 (X : FirstDerived R) : Prop :=
  ∃ P : BoundedCoh R, NativeBoundedProjective31 P ∧ Nonempty ((qAc R).obj P ≅ X)

def nativePerfectK31 (R : Type u) [CommRing R] : BoundedCoh R → Prop :=
  fun X => FirstDerivedPerfect31 ((qAc R).obj X)

theorem firstDerivedPerfect31_iff_of_iso {X Y : FirstDerived R} (e : X ≅ Y) :
    FirstDerivedPerfect31 X ↔ FirstDerivedPerfect31 Y := by
  constructor
  · rintro ⟨P, hP, ⟨i⟩⟩
    exact ⟨P, hP, ⟨i.trans e⟩⟩
  · rintro ⟨P, hP, ⟨i⟩⟩
    exact ⟨P, hP, ⟨i.trans e.symm⟩⟩

theorem nativePerfectK31_of_projective {P : BoundedCoh R} (hP : NativeBoundedProjective31 P) :
    nativePerfectK31 R P :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

theorem nativePerfectK31_iff_of_derivedIso {X Y : BoundedCoh R} (e : (qAc R).obj X ≅ (qAc R).obj Y) :
    nativePerfectK31 R X ↔ nativePerfectK31 R Y :=
  firstDerivedPerfect31_iff_of_iso e

theorem nativePerfectK31_iff_of_quasi {X Y : BoundedCoh R} (g : X ⟶ Y)
    (hg : Quasi (show Chain X.cochain Y.cochain from g)) :
    nativePerfectK31 R X ↔ nativePerfectK31 R Y := by
  have hW : (quasiIso R) g := hg
  letI : IsIso ((qAc R).map g) := qAc_inverts (R:=R) g hW
  exact nativePerfectK31_iff_of_derivedIso (asIso ((qAc R).map g))

theorem nativePerfectK31_of_quasi_from_projective {P X : BoundedCoh R}
    (hP : NativeBoundedProjective31 P) (g : P ⟶ X)
    (hg : Quasi (show Chain P.cochain X.cochain from g)) :
    nativePerfectK31 R X :=
  (nativePerfectK31_iff_of_quasi g hg).mp (nativePerfectK31_of_projective hP)

theorem nativePerfectK31_of_projective_roof {P X Y : BoundedCoh R}
    (hP : NativeBoundedProjective31 P) (g : P ⟶ Y) (f : X ⟶ Y)
    (hg : Quasi (show Chain P.cochain Y.cochain from g))
    (hf : Quasi (show Chain X.cochain Y.cochain from f)) :
    nativePerfectK31 R X :=
  (nativePerfectK31_iff_of_quasi f hf).mpr (nativePerfectK31_of_quasi_from_projective hP g hg)

#print axioms NativeBoundedProjective31
#print axioms FirstDerivedPerfect31
#print axioms nativePerfectK31
#print axioms firstDerivedPerfect31_iff_of_iso
#print axioms nativePerfectK31_of_projective
#print axioms nativePerfectK31_iff_of_derivedIso
#print axioms nativePerfectK31_iff_of_quasi
#print axioms nativePerfectK31_of_quasi_from_projective
#print axioms nativePerfectK31_of_projective_roof
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
