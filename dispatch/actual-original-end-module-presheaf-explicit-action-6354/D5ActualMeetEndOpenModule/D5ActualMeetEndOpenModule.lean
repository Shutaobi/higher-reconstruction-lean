import D5ActualMeetEndOnOpenScalarRingHom
import D5ActualMeetInsideEndReadRingHom
import D5ActualMeetEndInsideSeparated

/-! The genuine C_W(T) endomorphisms carry the actual O(W)-module
action: postcompose by the checked structure scalar acting on C_W(T).
The scalar map is a ring map by all same-T inside reads. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetEndOpenScalarRingHom (W : X.Opens) (T : X.Modules) :
    (X.presheaf.obj (op W)) →+* End (nativeActualMeetCoefficientSheaf W T) := by
  let S := nativeActualMeetEndOpenScalar W T
  let E (V : X.Opens) (h : V ≤ W) := nativeActualMeetInsideEndReadRingHom W V h T
  let A (V : X.Opens) (h : V ≤ W) :
      (X.presheaf.obj (op W)) →+* NativeActualEndOnOpen T V :=
    (nativeActualMeetEndOnOpenScalarRingHom V T).comp (nativeActualOpenRingRestriction W V h)
  have read (V : X.Opens) (h : V ≤ W) (a : chartRing W) : E V h (S a) = A V h a :=
    nativeActualMeetEndOpenScalar_insideRead W V h T a
  exact
    { toFun := S
      map_one' := by
        apply nativeActualMeetEnd_eq_of_insideReads W T
        intro V h
        change E V h (S 1) = E V h 1
        exact (read V h 1).trans ((A V h).map_one.trans (E V h).map_one.symm)
      map_zero' := by
        apply nativeActualMeetEnd_eq_of_insideReads W T
        intro V h
        change E V h (S 0) = E V h 0
        exact (read V h 0).trans ((A V h).map_zero.trans (E V h).map_zero.symm)
      map_add' a b := by
        apply nativeActualMeetEnd_eq_of_insideReads W T
        intro V h
        change E V h (S (a + b)) = E V h (S a + S b)
        calc
          _ = A V h (a + b) := read V h (a + b)
          _ = A V h a + A V h b := (A V h).map_add a b
          _ = E V h (S a) + E V h (S b) :=
            congrArg₂ (fun x y : NativeActualEndOnOpen T V => x + y) (read V h a).symm (read V h b).symm
          _ = _ := ((E V h).map_add (S a) (S b)).symm
      map_mul' a b := by
        apply nativeActualMeetEnd_eq_of_insideReads W T
        intro V h
        change E V h (S (a * b)) = E V h (S a * S b)
        calc
          _ = A V h (a * b) := read V h (a * b)
          _ = A V h a * A V h b := (A V h).map_mul a b
          _ = E V h (S a) * E V h (S b) :=
            congrArg₂ (fun x y : NativeActualEndOnOpen T V => x * y) (read V h a).symm (read V h b).symm
          _ = _ := ((E V h).map_mul (S a) (S b)).symm }

def nativeActualMeetEndOpenModule (W : X.Opens) (T : X.Modules) :
    Module (X.presheaf.obj (op W)) (End (nativeActualMeetCoefficientSheaf W T)) :=
  (nativeActualMeetEndOpenScalarRingHom W T).toModule

theorem nativeActualMeetEndOpenModule_smul (W : X.Opens) (T : X.Modules)
    (a : chartRing W) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    @SMul.smul (X.presheaf.obj (op W)) (End (nativeActualMeetCoefficientSheaf W T))
      (nativeActualMeetEndOpenModule W T).toSMul a f =
        nativeActualMeetEndOpenScalar W T a * f := rfl

#print axioms nativeActualMeetEndOpenScalarRingHom
#print axioms nativeActualMeetEndOpenModule
#print axioms nativeActualMeetEndOpenModule_smul
end HigherReconstruction.D5ActualAffine
end
