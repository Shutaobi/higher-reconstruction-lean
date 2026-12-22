import HigherReconstruction.HR67GZOriginalTimeAggregate
import HigherReconstruction.HR67GZOriginalNativeGeneratorSignedDegrees

/-! The original signed moment lives in degree −1, including at a loop.
In particular its degree-zero projection is zero, independently of
any weak comparison or any time differential equation. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg Literal
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

private theorem originalUncutMomentTerm_signed_grade (a : J) :
    homogeneous (-1) (originalUncutMomentTerm (k:=k) q a) := by
  have ha := originalNativeSingleton_atoms_homogeneous (k:=k) q a (q.src a)
  have hpos : homogeneous (-1)
      (prod (Literal.atom (q:=PCDual.GZ.gamma q) (q.src a) [original a])
        (Literal.atom (q:=PCDual.GZ.gamma q) (q.dst a) [reverse a])) :=
    prod_homogeneous ha.1 ha.2.1
  have hneg : homogeneous (-1)
      (prod (Literal.atom (q:=PCDual.GZ.gamma q) (q.dst a) [reverse a])
        (Literal.atom (q:=PCDual.GZ.gamma q) (q.src a) [original a])) :=
    prod_homogeneous ha.2.1 ha.1
  intro p hp
  rw [originalUncutMomentTerm, Pi.sub_apply, hpos p hp, hneg p hp, sub_zero]

theorem originalUncutMoment_signed_grade (s : Finset J) :
    homogeneous (-1) (originalUncutMoment (k:=k) q s) := by
  intro p hp
  rw [originalUncutMoment, Finset.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => originalUncutMomentTerm_signed_grade q a p hp)

theorem originalUncutMoment_degreeZero_zero (s : Finset J) :
    degreeProjection 0 (originalUncutMoment (k:=k) q s) =
      (0 : ZeroArray k (PCDual.GZ.gamma q)) := by
  funext p
  change originalUncutMoment (k:=k) q s p.val = 0
  apply originalUncutMoment_signed_grade q s
  rw [p.property]
  decide

#print axioms originalUncutMoment_signed_grade
#print axioms originalUncutMoment_degreeZero_zero
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
