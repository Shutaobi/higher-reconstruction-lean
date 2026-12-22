import D5ActualProjectiveEndTracePairing
import D5ActualFreeEndTraceScalarRead
import D5ActualChartFreeRetractLocalization
import D5ActualSectionsEndQCLocalization

/-! The chart trace of the actual T retract respects the actual
ring restriction. It uses the given End localization on the
same sections, and both defining naturality squares of the T
retract, not a new choice of section transport. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {U : X.Opens}
  {I : Type v} [Fintype I] [DecidableEq I]

def nativeActualEndSandwichOnChart (P : NativeActualChartFreeRetract T U I)
    (V : X.Opens) (hV : V ≤ U) (f : NativeActualEndOnOpen T V) :
    Module.End (X.presheaf.obj (op V)) (I → X.presheaf.obj (op V)) := by
  let A : CommRingCat.{u} := X.presheaf.obj (op V)
  let i : chartSections V T →ₗ[A] (I → A) := P.inclusion V hV
  let p : (I → A) →ₗ[A] chartSections V T := P.projection V hV
  exact actualEndSandwich (R := A) i p f

theorem nativeActualEndTraceOfRetract_reads_face
    (P : NativeActualChartFreeRetract T U I) (W : X.Opens) (h : W ≤ U)
    {S : Submonoid (X.presheaf.obj (op U))}
    (F : NativeActualEndLocalization U W h T S)
    (f : NativeActualEndOnOpen T U) :
    (X.presheaf.map (homOfLE h).op).hom
      (Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P U le_rfl f))) =
      Matrix.trace (actualFreeEndMatrixEquiv (nativeActualEndSandwichOnChart P W h (F.map f))) := by
  let A : CommRingCat.{u} := X.presheaf.obj (op U)
  let B : CommRingCat.{u} := X.presheaf.obj (op W)
  let r : A →+* B := (X.presheaf.map (homOfLE h).op).hom
  let q := nativeActualSectionsRestriction U W h T
  apply actualFreeEndTrace_reads_scalars r
  intro i j
  let u : I → A := Pi.single j 1
  let w : I → B := Pi.single j 1
  have unitRead : (fun k => r (u k)) = w := by
    funext k
    change r ((Pi.single j (1 : A) : I → A) k) = (Pi.single j (1 : B) : I → B) k
    by_cases hj : k = j
    · subst k
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  have projectionRead : q (P.projection U le_rfl u) = P.projection W h w := by
    have hp := P.readProjection le_rfl h u
    change q (P.projection U le_rfl u) = P.projection W h (fun k => r (u k)) at hp
    rw [unitRead] at hp
    exact hp
  have lhs : nativeActualEndSandwichOnChart P U le_rfl f u i =
      P.inclusion U le_rfl (f (P.projection U le_rfl u)) i := rfl
  have rhs : nativeActualEndSandwichOnChart P W h (F.map f) w i =
      P.inclusion W h (F.map f (P.projection W h w)) i := rfl
  change r (nativeActualEndSandwichOnChart P U le_rfl f u i) =
    nativeActualEndSandwichOnChart P W h (F.map f) w i
  rw [lhs, rhs]
  calc
    _ = P.inclusion W h (q (f (P.projection U le_rfl u))) i :=
      (P.readInclusion le_rfl h (f (P.projection U le_rfl u)) i).symm
    _ = P.inclusion W h (F.map f (q (P.projection U le_rfl u))) i :=
      congrArg (fun y : chartSections W T => P.inclusion W h y i)
        (F.reads f (P.projection U le_rfl u)).symm
    _ = _ := congrArg (fun y : chartSections W T => P.inclusion W h (F.map f y) i) projectionRead

#print axioms nativeActualEndSandwichOnChart
#print axioms nativeActualEndTraceOfRetract_reads_face
end HigherReconstruction.D5ActualAffine
end
