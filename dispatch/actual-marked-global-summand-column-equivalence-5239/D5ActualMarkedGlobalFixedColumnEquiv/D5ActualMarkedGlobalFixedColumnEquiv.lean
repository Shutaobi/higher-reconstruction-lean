import D5ActualMarkedGlobalColumnSandwich
import HigherReconstruction.D5GeoCechColumnQuotient

/-! Evaluate the actual global two-marked End corner at the original
free unit. This is the individual central column equivalence required
by the literal Time.column-to-labelled-sections comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (a : R →+* chartRing (⊤ : X.Opens))
variable {T : X.Modules} {e : End T}

def nativeActualMarkedGlobalFixedColumnEquiv
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) (P : NativeActualMarkedModuleSummand T e) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections P.summand) :=
      nativeActualGlobalSectionBaseModule a P.summand
    Time.fixed (R := R) e (End.of (p ≫ j)) ≃ₗ[R] NativeActualGlobalSections P.summand := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections P.summand) :=
    nativeActualGlobalSectionBaseModule a P.summand
  let F := Time.fixed (R := R) e (End.of (p ≫ j))
  let I := nativeActualMarkedGlobalColumnInclusion a p P
  let D := nativeActualMarkedGlobalColumnRead a j P
  let I' : NativeActualGlobalSections P.summand →ₗ[R] F :=
    I.codRestrict F (fun x => (Time.mem_fixed e (End.of (p ≫ j)) (I x)).2 (by
      calc
        _ = I (D (I x)) := (nativeActualMarkedGlobalColumnInclusion_read a j p P (I x)).symm
        _ = I x := congrArg (fun y : NativeActualGlobalSections P.summand => I y)
          (nativeActualMarkedGlobalColumnRead_inclusion a j p split P x)))
  let D' := D.comp F.subtype
  refine { toFun := D', invFun := I', map_add' := D'.map_add, map_smul' := D'.map_smul
           left_inv := ?_, right_inv := ?_ }
  · intro x
    apply Subtype.ext
    exact (nativeActualMarkedGlobalColumnInclusion_read a j p P x.1).trans
      ((Time.mem_fixed e (End.of (p ≫ j)) x.1).1 x.property)
  · exact nativeActualMarkedGlobalColumnRead_inclusion a j p split P

#print axioms nativeActualMarkedGlobalFixedColumnEquiv
end HigherReconstruction.D5ActualAffine
end
