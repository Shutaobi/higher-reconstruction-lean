import D5ActualMeetFunctionalBlockInsideRead

/-! The actual affine End bijection for O × T gives the functional
bijection by its literal off-diagonal block. There is no supplied
comparison of a separately named dual sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} (T : X.Modules) (W : X.Opens)

theorem nativeActualMeetInsideFunctionalRead_bijective
    (he : Function.Bijective (nativeActualMeetInsideEndRead W W le_rfl
      (nativeActualFunctionalBlockAmbient T))) :
    Function.Bijective
      (nativeActualMeetInsideMorphismRead W W le_rfl :
        NativeActualMeetFunctionalHom T W → NativeActualFunctionalOnOpen T W) := by
  let B := nativeActualFunctionalBlockAmbient T
  let e := nativeActualMeetInsideEndRead W W le_rfl B
  let F : NativeActualMeetFunctionalHom T W → NativeActualFunctionalOnOpen T W :=
    nativeActualMeetInsideMorphismRead W W le_rfl
  let i := nativeActualMeetFunctionalIntoBlock T W
  let j := nativeActualMeetFunctionalOutOfBlock T W
  let a := nativeActualFunctionalLinearIntoBlock T W
  let b := nativeActualFunctionalLinearOutOfBlock T W
  constructor
  · intro f g h
    have eq : e (i f) = e (i g) :=
      (nativeActualMeetFunctionalIntoBlock_insideRead T W f).trans
        ((congrArg a h).trans (nativeActualMeetFunctionalIntoBlock_insideRead T W g).symm)
    exact (nativeActualMeetFunctionalOutOfBlock_into T W f).symm.trans
      ((congrArg j (he.injective eq)).trans (nativeActualMeetFunctionalOutOfBlock_into T W g))
  · intro f
    obtain ⟨g, hg⟩ := he.surjective (a f)
    refine ⟨j g, ?_⟩
    calc
      F (j g) = b (e g) := nativeActualMeetFunctionalOutOfBlock_insideRead T W g
      _ = b (a f) := congrArg b hg
      _ = f := nativeActualFunctionalLinearOutOfBlock_into T W f

#print axioms nativeActualMeetInsideFunctionalRead_bijective
end HigherReconstruction.D5ActualAffine
end
