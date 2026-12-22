import D5ActualFibreBivariatePrimeChains
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Transfer the native bivariate chain bound back to the literal Bool
polynomial ring used by the actual old Wire residue fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

private def actualFibreBoolOptionUnit : Bool ≃ Option PUnit where
  toFun
    | false => none
    | true => some PUnit.unit
  invFun := Option.isSome
  left_inv b := by
    cases b
    · rfl
    · rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some t => cases t; rfl

def actualFibreBoolPolynomialEquiv (F : Type u) [Field F] :
    MvPolynomial Bool F ≃+* Polynomial (Polynomial F) :=
  ((MvPolynomial.renameEquiv F actualFibreBoolOptionUnit).toRingEquiv.trans
    (MvPolynomial.optionEquivLeft F PUnit).toRingEquiv).trans
      (Polynomial.mapEquiv (MvPolynomial.pUnitAlgEquiv F).toRingEquiv)

theorem actualFibreBoolPolynomial_dimensionTwo (F : Type u) [Field F] :
    ActualPolynomialFibreDimensionTwo F := by
  intro P hp
  rintro ⟨t,ht,htP,s,hs,hst,r,hr,_,hrs⟩
  let e := actualFibreBoolPolynomialEquiv F
  let f := e.symm.toRingHom
  have onto : Function.Surjective f := e.symm.surjective
  have mono := strictMono_comap_unitScaled f (unitScaled_of_surjective f onto)
  exact actualFibreBivariatePolynomial_no_three (P.comap f) (hp.comap f)
    ⟨t.comap f, ht.comap f, mono htP, s.comap f, hs.comap f, mono hst,
      r.comap f, hr.comap f, bot_le, mono hrs⟩

#print axioms actualFibreBoolPolynomialEquiv
#print axioms actualFibreBoolPolynomial_dimensionTwo
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
