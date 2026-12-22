import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYLiftStrict31
import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYFromTheta31
import HigherReconstruction.DiagonalEnhancementHom

/-! Under the explicit actual Θ full-faithfulness input, the same
verified all-degree evaluation now inhabits the original project
Table.Arrow interface. The only target change is the literal
Hom-universe lift. No original marked or Hochschild arrow is presumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh BoundedQuotient PointRecovery.Morita
open TableHomLift31 (liftTable liftHGradeEquiv31)
open DiagonalClasses (H cls exacts onH)
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "K" => nativePerfectK31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "W" => nativeWordTable31 k K
local notation "L" => actualSYWordLiftStrict31 k hCW

theorem actualSYWordLift_onH31 (A B : BoundedCoh R) (n : ℤ) (z : H ((W).hom A B) n) :
    onH ((L).map A B) n z =
      liftHGradeEquiv31 ((SY).hom A B) n (actualSYWordOnH31 k hCW A B n z) := by
  obtain ⟨a,rfl⟩ := (exacts ((W).hom A B) n).mkQ_surjective z
  rfl

theorem actualSYWordLift_quasi31 (hΘ : ActualSYThetaNativeFullFaithful31 k hCW)
    (A B : BoundedCoh R) : DiagonalTower.Quasi ((L).map A B) := by
  apply Table.quasi_of_bij
  intro n
  have h : (fun z => onH ((L).map A B) n z) =
      ((liftHGradeEquiv31 ((SY).hom A B) n) ∘ (actualSYWordOnH31 k hCW A B n)) :=
    funext (actualSYWordLift_onH31 k hCW A B n)
  change Function.Bijective (fun z => onH ((L).map A B) n z)
  rw [h]
  exact (liftHGradeEquiv31 ((SY).hom A B) n).bijective.comp
    (actualSYWordOnH_bijective31 k hCW hΘ A B n)

def actualSYWordLiftArrow31 (hΘ : ActualSYThetaNativeFullFaithful31 k hCW) :
    (W).Arrow (liftTable SY) where
  f A B := (L).map A B
  one A := (L).unit A
  mul e y x := (L).comp e y x
  quasi A B := actualSYWordLift_quasi31 k hCW hΘ A B

#print axioms actualSYWordLift_onH31
#print axioms actualSYWordLift_quasi31
#print axioms actualSYWordLiftArrow31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
