import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle31

/-! The actual Periodic category has cones whenever the original
table supplies its genuine representable tests on the very same
degree-zero cochains. No extra homogeneous skeleton is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (exacts)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T

theorem actualNativeTestPeriodicCones31
    (h : ∀ {X Y : S} (f : T.ZMap X Y 0), ∃ (Z : S) (t : T.Test X Y Z), t.f=f ∧ t.represents) :
    (C₀).Cones := by
  intro X Y a ha
  let a' : (C₀).W X Y 0 := ⟨a,ha⟩
  let x := (gr X Y 0).symm a'
  obtain ⟨z,hz⟩ := (exacts (T.hom X Y) 0).mkQ_surjective x
  obtain ⟨Z,t,ht,hr⟩ := h z
  have hf : (gr X Y 0 (Table.degreeZero t.f)).val = a := by
    have he : gr X Y 0 (Table.degreeZero t.f) = a' := by
      rw [ht]
      exact (congrArg (gr X Y 0) hz).trans ((gr X Y 0).apply_symm_apply a')
    exact congrArg Subtype.val he
  refine ⟨Z,(gr Y Z 0 (Table.degreeZero t.i)).val,
      (gr Z X (0+1) (actualNativeTestConnectingClass31 t hr)).val,?_⟩
  rw [← hf]
  exact actualNativeTestPeriodicTriangle31 t hr

#print axioms actualNativeTestPeriodicCones31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
