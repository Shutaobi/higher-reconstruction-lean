import D5ActualSpecModuleGermBasicOpen
import Mathlib.Algebra.Category.Grp.Limits

/-! Reads on genuine principal opens of the actual affine chart detect
the stalk maps and the actual sheaf endomorphism. Equality of an
abstract module model is not used. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable (A : CommRingCat.{u}) {T : (Spec A).Modules}

theorem nativeSpec_actualEnd_stalkEq_of_basicReads (f g : T ⟶ T)
    (reads : ∀ (a : A) (s : chartSections (PrimeSpectrum.basicOpen a) T),
      evalLinear (PrimeSpectrum.basicOpen a) T f s = evalLinear (PrimeSpectrum.basicOpen a) T g s)
    (x : Spec A) :
    (nativeActualAddStalkFunctor x).map f = (nativeActualAddStalkFunctor x).map g := by
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨a, hx, s, hs⟩ := nativeSpec_actualGerm_exists_basicOpen A T x t
  rw [← hs]
  calc
    _ = nativeActualAddGerm T (PrimeSpectrum.basicOpen a) x hx (evalLinear (PrimeSpectrum.basicOpen a) T f s) :=
      nativeActualAddStalk_germ f (PrimeSpectrum.basicOpen a) x hx s
    _ = nativeActualAddGerm T (PrimeSpectrum.basicOpen a) x hx (evalLinear (PrimeSpectrum.basicOpen a) T g s) :=
      congrArg (nativeActualAddGerm T (PrimeSpectrum.basicOpen a) x hx) (reads a s)
    _ = _ := (nativeActualAddStalk_germ g (PrimeSpectrum.basicOpen a) x hx s).symm

theorem nativeSpec_actualEnd_eq_of_basicReads (f g : T ⟶ T)
    (reads : ∀ (a : A) (s : chartSections (PrimeSpectrum.basicOpen a) T),
      evalLinear (PrimeSpectrum.basicOpen a) T f s = evalLinear (PrimeSpectrum.basicOpen a) T g s) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W'
  apply ConcreteCategory.hom_ext
  intro s
  let W : (Spec A).Opens := unop W'
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (Spec A)) := ⟨T.val.presheaf, T.isSheaf⟩
  change evalLinear W T f s = evalLinear W T g s
  apply TopCat.Presheaf.section_ext (X:=TopCat.of (Spec A)) F W
  intro x hx
  calc
    _ = (nativeActualAddStalkFunctor x).map f (nativeActualAddGerm T W x hx s) :=
      (nativeActualAddStalk_germ f W x hx s).symm
    _ = (nativeActualAddStalkFunctor x).map g (nativeActualAddGerm T W x hx s) :=
      congrArg (fun k : (nativeActualAddStalkFunctor x).obj T ⟶ (nativeActualAddStalkFunctor x).obj T =>
        k (nativeActualAddGerm T W x hx s)) (nativeSpec_actualEnd_stalkEq_of_basicReads A f g reads x)
    _ = _ := nativeActualAddStalk_germ g W x hx s

#print axioms nativeSpec_actualEnd_stalkEq_of_basicReads
#print axioms nativeSpec_actualEnd_eq_of_basicReads

end HigherReconstruction.D5ActualAffine
end
