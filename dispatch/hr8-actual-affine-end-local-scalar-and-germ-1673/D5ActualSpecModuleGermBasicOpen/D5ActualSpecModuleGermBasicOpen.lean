import D5ActualOriginalFreeSplitStalk
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! Germs of the given sheaf on the actual affine scheme may be read on
its genuine principal opens. Neither the section module nor its chart is
replaced by an abstract localization model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable (A : CommRingCat.{u}) (T : (Spec A).Modules)

theorem nativeSpec_actualGerm_exists_basicOpen
    (x : Spec A) (t : (nativeActualAddStalkFunctor x).obj T) :
    ∃ (a : A) (hx : x ∈ (PrimeSpectrum.basicOpen a : (Spec A).Opens))
      (s : T.val.presheaf.obj (op (PrimeSpectrum.basicOpen a : (Spec A).Opens))),
      nativeActualAddGerm (X:=Spec A) T (PrimeSpectrum.basicOpen a : (Spec A).Opens) x hx s = t := by
  have basis : TopologicalSpace.Opens.IsBasis
      (Set.range fun a : A => (PrimeSpectrum.basicOpen a : (Spec A).Opens)) :=
    PrimeSpectrum.isBasis_basic_opens (R:=A)
  obtain ⟨U, hx, ⟨a, ha⟩, s, hs⟩ :=
    TopCat.Presheaf.germ_exist_of_isBasis (X:=TopCat.of (Spec A)) basis T.val.presheaf x t
  subst U
  exact ⟨a, hx, s, hs⟩

theorem nativeSpec_actualGerm_eq_on_commonBasicOpen
    {U V : (Spec A).Opens} (x : Spec A) (hxU : x ∈ U) (hxV : x ∈ V)
    (s : chartSections U T) (t : chartSections V T)
    (e : nativeActualAddGerm T U x hxU s = nativeActualAddGerm T V x hxV t) :
    ∃ (a : A) (_hx : x ∈ (PrimeSpectrum.basicOpen a : (Spec A).Opens))
      (leU : PrimeSpectrum.basicOpen a ≤ U) (leV : PrimeSpectrum.basicOpen a ≤ V),
      nativeActualSectionsRestriction U (PrimeSpectrum.basicOpen a) leU T s =
        nativeActualSectionsRestriction V (PrimeSpectrum.basicOpen a) leV T t := by
  have basis : TopologicalSpace.Opens.IsBasis
      (Set.range fun a : A => (PrimeSpectrum.basicOpen a : (Spec A).Opens)) :=
    PrimeSpectrum.isBasis_basic_opens (R:=A)
  obtain ⟨W, hxW, ⟨a, ha⟩, leU, leV, eq⟩ :=
    TopCat.Presheaf.germ_eq_of_isBasis (X:=TopCat.of (Spec A)) basis T.val.presheaf x hxU hxV e
  subst W
  exact ⟨a, hxW, leU, leV, eq⟩

#print axioms nativeSpec_actualGerm_exists_basicOpen
#print axioms nativeSpec_actualGerm_eq_on_commonBasicOpen

end HigherReconstruction.D5ActualAffine
end
