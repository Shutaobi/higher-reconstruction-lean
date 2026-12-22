import D5GeoOriginalFamilyCompleteModuleRead
import HigherReconstruction.D5GeoCompletedChartGermEnd

/-! The two actual chart End comparators read the same original
endomorphism on the actual disk and completed section modules. The
completion comparison is the existing original-section comparison,
before the t-cut, and no fresh projective frame is used. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    (A V : Type u) [CommRing A] [Algebra (Cartan K) A] [Algebra (Ambient K) A]
    [Algebra (Total K) A] [IsScalarTower (Ambient K) (Total K) A]
    [AddCommGroup V] [Module A V]
    [Module (Cartan K) V] [IsScalarTower (Cartan K) A V]
    [Module (Ambient K) V] [IsScalarTower (Ambient K) A V]
    [IsScalarTower (Cartan K) (Ambient K) V]
    [Module.Finite A V] [Module.Projective A V]
local notation "B" => Cartan K
local notation "O" => Base K
local notation "U" => Ambient K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "E" => Module.End A V
local notation "hE" => chart_end_on_target (K:=K) (T:=A) (F:=V)

include A in
omit [CharZero K] [Algebra (Cartan K) (Base K)] [Algebra (Cartan K) A]
    [Module (Cartan K) V] [IsScalarTower (Cartan K) A V]
    [IsScalarTower (Cartan K) (Ambient K) V] [Module.Finite A V] [Module.Projective A V] in
theorem nativeOriginalChartModule_onTarget : OnFamily (K:=K) V := by
  intro x
  rw [← IsScalarTower.algebraMap_smul A (universalH K),
    IsScalarTower.algebraMap_apply (Ambient K) (Total K) A, universal_zero, map_zero, zero_smul]

local notation "hV" => nativeOriginalChartModule_onTarget (K:=K) A V

theorem nativeOriginalChart_diskMark_reads_originalAction (f : E) :
    letI := diskModule c mark hV
    ∀ x : O ⊗[B] V,
      chartEnd («B»:=B) O A V ((1 : O) ⊗ₜ[B] f) (pullSections («B»:=B) O A V x) =
        pullSections («B»:=B) O A V
          (familyRestriction c mark hV hV (f.restrictScalars U) x) := by
  letI := diskModule c mark hV
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    change chartEnd («B»:=B) O A V ((1 : O) ⊗ₜ[B] f) (pullSections («B»:=B) O A V (a ⊗ₜ[B] v)) =
      pullSections («B»:=B) O A V (a ⊗ₜ[B] f v)
    rw [chartEnd_action, one_mul]

private theorem completedEnd_original_on_nativeSections (f : E) :
    letI := familyAlgebra c mark hE
    ∀ y : R ⊗[U] V,
      completedEnd c mark A V (originalSection c (Γ:=E) f) (pullSections («B»:=U) R A V y) =
        pullSections («B»:=U) R A V ((f.restrictScalars U).baseChange R y) := by
  letI := familyAlgebra c mark hE
  let q : R ⊗[U] V →+ ((A ⊗[U] R) ⊗[A] V) :=
    (pullSections («B»:=U) R A V).toAddMonoidHom
  let d : ((A ⊗[U] R) ⊗[A] V) →+ ((A ⊗[U] R) ⊗[A] V) :=
    (completedEnd c mark A V (originalSection c (Γ:=E) f)).toAddMonoidHom
  let g : R ⊗[U] V →+ R ⊗[U] V := ((f.restrictScalars U).baseChange R).toAddMonoidHom
  intro y
  change d (q y) = q (g y)
  induction y using TensorProduct.induction_on with
  | zero => rw [q.map_zero, d.map_zero, g.map_zero, q.map_zero]
  | add x y hx hy => rw [q.map_add, d.map_add, g.map_add, q.map_add, hx, hy]
  | tmul a v =>
    change completedEnd c mark A V (originalSection c (Γ:=E) f)
        (pullSections («B»:=U) R A V (a ⊗ₜ[U] v)) =
      pullSections («B»:=U) R A V ((f.restrictScalars U).baseChange R (a ⊗ₜ[U] v))
    simp only [LinearMap.baseChange_tmul, pullSections_tmul]
    exact completedEnd_original c mark A V f _ v

theorem nativeOriginalChart_completeMark_reads_sameDiskAction (f : E) :
    letI := familyAlgebra c mark hE
    letI := diskModule c mark hV
    ∀ x : R ⊗[D] (O ⊗[B] V),
      completedEnd c mark A V (originalSection c (Γ:=E) f)
        (pullSections («B»:=U) R A V (nativeFamilyCompleteModuleRead c mark hV x)) =
      pullSections («B»:=U) R A V (nativeFamilyCompleteModuleRead c mark hV
        ((familyRestriction c mark hV hV (f.restrictScalars U)).baseChange R x)) := by
  letI := familyAlgebra c mark hE
  letI := diskModule c mark hV
  intro x
  rw [nativeFamilyCompleteModuleRead_natural]
  exact completedEnd_original_on_nativeSections c mark A V f _

#print axioms nativeOriginalChartModule_onTarget
#print axioms nativeOriginalChart_diskMark_reads_originalAction
#print axioms nativeOriginalChart_completeMark_reads_sameDiskAction

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
