import HigherReconstruction.DiagonalWalkCohomSignNeg31

/-! A literal chain restriction stays the same linear map when both
differentials change global sign. The identity-on-cycle class
equivalences conjugate the two induced maps. -/

noncomputable section
namespace HigherReconstruction.DiagonalClasses
open DiagonalTower DiagonalEnriched
universe u v
variable {R : Type u} [CommRing R] {D E : Cochain.{u,v} R}
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 143000

def chainNegDiff31 (f : Chain D E) : Chain (cochainNegDiff31 D) (cochainNegDiff31 E) where
  app := f.app
  comm n x := by
    change -(E.d n (f.app n x))=f.app (n+1) (-(D.d n x))
    rw [map_neg,f.comm]

theorem cohomSignNeg_natural31 (f : Chain D E) (n : ℤ) (x : H (cochainNegDiff31 D) n) :
    cohomSignNegEquiv31 E n (onH (chainNegDiff31 f) n x) =
      onH f n (cohomSignNegEquiv31 D n x) := by
  obtain ⟨c,rfl⟩ := (exacts (cochainNegDiff31 D) n).mkQ_surjective x
  change cls E n (cycleNegTo31 E n (onCycles (chainNegDiff31 f) n c)) =
    cls E n (onCycles f n (cycleNegTo31 D n c))
  exact congrArg (cls E n) (Subtype.ext rfl)

theorem cohomSignNegOnH_bij31 (f : Chain D E) (n : ℤ) :
    Function.Bijective (onH (chainNegDiff31 f) n) ↔ Function.Bijective (onH f n) := by
  let A := cohomSignNegEquiv31 D n
  let B := cohomSignNegEquiv31 E n
  have e : (fun x => B (onH (chainNegDiff31 f) n x)) = fun x => onH f n (A x) :=
    funext (cohomSignNeg_natural31 f n)
  constructor
  · intro h
    have e' : (fun x => B (onH (chainNegDiff31 f) n (A.symm x))) = onH f n := by
      funext x
      exact (congrFun e (A.symm x)).trans (congrArg (onH f n) (A.apply_symm_apply x))
    rw [←e']
    exact B.bijective.comp (h.comp A.symm.bijective)
  · intro h
    have e' : (fun x => B.symm (onH f n (A x))) = onH (chainNegDiff31 f) n := by
      funext x
      exact (congrArg B.symm (congrFun e x).symm).trans (B.symm_apply_apply _)
    rw [←e']
    exact B.symm.bijective.comp (h.comp A.bijective)

#print axioms chainNegDiff31
#print axioms cohomSignNeg_natural31
#print axioms cohomSignNegOnH_bij31
end HigherReconstruction.DiagonalClasses
end
