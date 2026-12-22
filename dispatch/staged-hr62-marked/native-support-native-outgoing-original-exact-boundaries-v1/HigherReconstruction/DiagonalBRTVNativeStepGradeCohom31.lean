import HigherReconstruction.DiagonalBRTVNativeOutgoingPair31

/-! Reindexing the actual cochain differential by one degree.
Its exact boundaries, not merely its underlying cycles, are
the same native submodule after the actual grade read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k}

theorem actualNativeStepGrade_boundary31 (A : Cochain.{u,v} k) (p : ℤ) (a : A.X (p+1)) :
    a ∈ DiagonalEnriched.boundaries (actualNativeStepGradeCochain31 A) p ↔
      a ∈ DiagonalEnriched.boundaries A (p+1) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, m+1=p := ⟨p-1,by omega⟩
  exact (DiagonalEnriched.boundary_at (D:=actualNativeStepGradeCochain31 A) (n:=m) a).trans
    (DiagonalEnriched.boundary_at (D:=A) (n:=m+1) a).symm

theorem actualNativeStepGrade_exacts31 (A : Cochain.{u,v} k) (p : ℤ) :
    exacts (actualNativeStepGradeCochain31 A) p = exacts A (p+1) := by
  ext z
  exact actualNativeStepGrade_boundary31 A p z.val

def actualNativeStepGradeH31 (A : Cochain.{u,v} k) (p : ℤ) :
    H (actualNativeStepGradeCochain31 A) p ≃ₗ[k] H A (p+1) :=
  Submodule.quotEquivOfEq _ _ (actualNativeStepGrade_exacts31 A p)

theorem actualNativeStepGradeH_cls31 (A : Cochain.{u,v} k) (p : ℤ) (a : cycles A (p+1)) :
    actualNativeStepGradeH31 A p (cls (actualNativeStepGradeCochain31 A) p a) =
      cls A (p+1) a :=
  Submodule.quotEquivOfEq_mk _ _ _ _

#print axioms actualNativeStepGrade_boundary31
#print axioms actualNativeStepGradeH31
#print axioms actualNativeStepGradeH_cls31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
