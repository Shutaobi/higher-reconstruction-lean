import HigherReconstruction.HR67SameFGenericBasicOpenDetection
import HigherReconstruction.HR67SameFGenericGlobalInjective
import HigherReconstruction.HR67SameFGenericPointDominates

/-! Injectivity of the literal generic section restriction for the same
original dense-open isomorphism. There is no extra chosen chart
representation of the fraction point. Nonzero coordinates on the
original integral affine cover are detected by the actual scheme
basic opens and the sections separate by the sheaf condition. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u v

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R] {I : Type v}

theorem nativeSameFGenericFromDenseOpenIso_appTop_injective
    {U : X.Opens} {W : (Spec R).Opens} (e : (U : Scheme) ≅ (W : Scheme))
    (hW : Dense W.1) (hU : Dense U.1)
    (V : I → X.Opens) (A : I → CommRingCat.{u}) (domains : ∀ i, IsDomain (A i))
    (ev : ∀ i, Spec (A i) ≅ (V i : Scheme)) (cover : (⨆ i, V i) = ⊤) :
    Function.Injective (nativeSameFGenericFromDenseOpenIso e hW).appTop.hom := by
  intro s t h
  refine nativeActualModuleSections_eq_of_restrictions (nativeStructureModule X) V ⊤
    (fun _ => le_top) (le_of_eq cover.symm) s t ?_
  intro i
  letI : IsDomain (A i) := domains i
  apply nativeSameFAffineOpenAppTop_detects_actualRestriction (V i) (ev i)
  exact nativeSameFGenericChartAppTop_eq_of_read_eq
    (nativeSameFGenericFromDenseOpenIso e hW)
    (nativeSameFGenericFromDenseOpenIso_range_in_open e hW hU)
    ((ev i).hom ≫ (V i).ι) h

#print axioms nativeSameFGenericFromDenseOpenIso_appTop_injective
end HigherReconstruction.D5ActualAffine
end
