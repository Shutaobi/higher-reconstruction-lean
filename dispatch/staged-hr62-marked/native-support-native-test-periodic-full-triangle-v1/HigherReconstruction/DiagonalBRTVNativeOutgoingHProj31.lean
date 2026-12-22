import HigherReconstruction.DiagonalBRTVNativeStepGradeCohom31
import HigherReconstruction.DiagonalBRTVNativeOutgoingInProj31
import HigherReconstruction.DiagonalBRTVNativeConeIncludeData31

/-! Exact class reads for the original outgoing projection and
inclusion. The top row is kept at the true original degree p+1. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower
open DiagonalClasses (H cycles cls cls_eq exacts onH onH_cls)
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k} (f : Chain A B)

def actualNativeOutgoingProjectCycle31 (p : ℤ) (x : cycles (actualNativeOutgoingPair31 f) p) :
    cycles A (p+1) := DiagonalClasses.onCycles (actualNativeOutgoingProject31 f) p x

def actualNativeOutgoingHProj31 (p : ℤ) : H (actualNativeOutgoingPair31 f) p →ₗ[k] H A (p+1) :=
  (actualNativeStepGradeH31 A p).toLinearMap.comp (onH (actualNativeOutgoingProject31 f) p)

theorem actualNativeOutgoingHProj_cls31 (p : ℤ) (x : cycles (actualNativeOutgoingPair31 f) p) :
    actualNativeOutgoingHProj31 f p (cls (actualNativeOutgoingPair31 f) p x) =
      cls A (p+1) (actualNativeOutgoingProjectCycle31 f p x) := by
  change actualNativeStepGradeH31 A p (onH (actualNativeOutgoingProject31 f) p
    (cls (actualNativeOutgoingPair31 f) p x)) = cls A (p+1) _
  rw [onH_cls]
  exact actualNativeStepGradeH_cls31 A p (actualNativeOutgoingProjectCycle31 f p x)

theorem actualNativeOutgoingInclude_clsZero31 (p : ℤ) (b : cycles B p) :
    onH (actualNativeOutgoingInclude31 f) p (cls B p b)=0 ↔
      ((0,b.val) : (actualNativeOutgoingPair31 f).X p) ∈
        DiagonalEnriched.boundaries (actualNativeOutgoingPair31 f) p := by
  rw [onH_cls]
  exact actualNativeClsZero_iff_boundary31 p (DiagonalClasses.onCycles (actualNativeOutgoingInclude31 f) p b)

theorem actualNativeOutgoingHProj_include31 (p : ℤ) (b : H B p) :
    actualNativeOutgoingHProj31 f p (onH (actualNativeOutgoingInclude31 f) p b)=0 := by
  obtain ⟨a,rfl⟩ := (exacts B p).mkQ_surjective b
  change actualNativeOutgoingHProj31 f p (onH (actualNativeOutgoingInclude31 f) p (cls B p a))=0
  rw [onH_cls,actualNativeOutgoingHProj_cls31]
  have h : actualNativeOutgoingProjectCycle31 f p (DiagonalClasses.onCycles (actualNativeOutgoingInclude31 f) p a)=0 :=
    Subtype.ext rfl
  rw [h,map_zero]

#print axioms actualNativeOutgoingHProj_cls31
#print axioms actualNativeOutgoingInclude_clsZero31
#print axioms actualNativeOutgoingHProj_include31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
