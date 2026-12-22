import HigherReconstruction.DiagonalBRTVCanonicalComplexOriginalProfile31

/-! Same-dimension consequence of the complex paper profile. No
stabilizing factors or domain hypothesis occur in this ring isomorphism:
the quotient map is conjugated by the two original Equation coordinate
isomorphisms. The actual dimension comparison used here is the ambient
variable count of the original minimal hypersurface equations. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar

variable {I I' R R' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra ℂ R] [_root_.Algebra ℂ R']
  (E : Equation ℂ I R) (F : Equation ℂ I' R') (M : Morse ℂ)

theorem originalRing_complex_of_profile_sameAmbient31
    (roots : HHPrimitive.Block.RootCondition ℂ) (p : E.OriginalProfile F M)
    (d : Fintype.card I = Fintype.card I') :
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[ℂ] R') := by
  have w := (E.split M).fixed_ambient (F.split M) roots ((E.profile_iff F M).mp p) d
  have c : Contact E.F F.F :=
    (E.split_contact M).trans (w.trans (F.split_contact M).symm)
  obtain ⟨a⟩ := c.quotient
  exact ⟨c, ⟨(E.coords.trans a).trans F.coords.symm⟩⟩

#print axioms originalRing_complex_of_profile_sameAmbient31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
