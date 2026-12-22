import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsTable31

/-! All homogeneous R-operators restrict along the actual coefficient
augmentation to the h=0 part of the native strict K(P,F) dg table.
This is on the same underlying maps, before any dg quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {A B C : BoundedCoh R}
set_option maxRecDepth 4700

private theorem nativeKoszulRestrictionRegradeZero31 {A' B' : BoundedCoh (P k I)}
    {p q : ℤ} (e : p=q) : regrade e (0 : Homogeneous A' B' p) = 0 := by
  cases e
  rfl

theorem nativeKoszulRestriction_mem31 (q : ℤ) (f : Homogeneous A B q) :
    restrictNativeHomogeneous31 s f ∈
      actualKoszulCohsHom31 (nativeKoszulObj31 s A) (nativeKoszulObj31 s B) q := by
  apply (actualKoszulCohsHom_mem31 _ _ q _).2
  let x : Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s B) q :=
    restrictNativeHomogeneous31 s f
  let zA : Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s A) (-1) := 0
  let zB : Homogeneous (restrictNativeBounded31 s B) (restrictNativeBounded31 s B) (-1) := 0
  have cA : compose x zA = 0 := by
    funext j
    apply LinearMap.ext
    intro a
    simp [compose_eval,zA]
  have cB : compose zB x = 0 := by
    funext j
    apply LinearMap.ext
    intro a
    simp [compose_eval,zB]
  change regrade (show (-1)+q=q+(-1) by omega) (compose x zA) =
    degreeSign (P k I) q • compose zB x
  rw [cA,cB,smul_zero]
  exact nativeKoszulRestrictionRegradeZero31 _

def nativeKoszulRestrictionGraded31 (q : ℤ) (f : Homogeneous A B q) :
    ((actualKoszulCohsTable31 F).hom
      (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).X q :=
  ⟨restrictNativeHomogeneous31 s f,nativeKoszulRestriction_mem31 s q f⟩

theorem nativeKoszulRestrictionGraded_val31 (q : ℤ) (f : Homogeneous A B q) :
    (nativeKoszulRestrictionGraded31 s q f).val = restrictNativeHomogeneous31 s f := rfl

theorem nativeKoszulRestrictionGraded_d31 (q : ℤ) (f : Homogeneous A B q) :
    ((actualKoszulCohsTable31 F).hom (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).d q
        (nativeKoszulRestrictionGraded31 s q f) =
      nativeKoszulRestrictionGraded31 s (q+1) (delta q f) := by
  apply Subtype.ext
  change ((actualCohsKLinearComplex31 (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).d q
    (nativeKoszulRestrictionGraded31 s q f)).val = restrictNativeHomogeneous31 s (delta q f)
  rw [actualCohsKLinear_d_read31,nativeKoszulRestrictionGraded_val31]
  exact (restrictNativeHomogeneous_delta31 s q f).symm

theorem nativeKoszulRestrictionGraded_id31 (A : BoundedCoh R) :
    nativeKoszulRestrictionGraded31 s 0 (idHom A) =
      (actualKoszulCohsTable31 F).id (nativeKoszulObj31 s A) :=
  Subtype.ext (restrictNativeHomogeneous_id31 s A)

theorem nativeKoszulRestriction_regrade31 {p q : ℤ} (e : p=q)
    (f : Homogeneous A B p) :
    restrictNativeHomogeneous31 s (regrade e f) =
      regrade e (restrictNativeHomogeneous31 s f) := by
  cases e
  rfl

theorem nativeKoszulRestrictionGraded_comp31 {p q n : ℤ} (e : p+q=n)
    (g : Homogeneous B C p) (f : Homogeneous A B q) :
    nativeKoszulRestrictionGraded31 s n (regrade ((add_comm q p).trans e) (compose g f)) =
      (actualKoszulCohsTable31 F).m e
        (nativeKoszulRestrictionGraded31 s p g) (nativeKoszulRestrictionGraded31 s q f) := by
  apply Subtype.ext
  change restrictNativeHomogeneous31 s (regrade ((add_comm q p).trans e) (compose g f)) =
    (actualCohsTableComp31 e (nativeKoszulRestrictionGraded31 s p g)
      (nativeKoszulRestrictionGraded31 s q f)).val
  rw [actualCohsTableComp_read31,nativeKoszulRestriction_regrade31,restrictNativeHomogeneous_comp31]
  simp only [nativeKoszulRestrictionGraded_val31]

#print axioms nativeKoszulRestriction_mem31
#print axioms nativeKoszulRestrictionGraded31
#print axioms nativeKoszulRestrictionGraded_val31
#print axioms nativeKoszulRestrictionGraded_d31
#print axioms nativeKoszulRestrictionGraded_id31
#print axioms nativeKoszulRestriction_regrade31
#print axioms nativeKoszulRestrictionGraded_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
