import HigherReconstruction.DiagonalBRTVNativeOutgoingHProj31
import HigherReconstruction.DiagonalBRTVNativeOutgoingProjectBoundaries31
import HigherReconstruction.DiagonalBRTVNativeOutgoingIncludeBoundaries31

/-! The three exact loci for the actual outgoing pair, proved from
its original row-boundary witnesses and actual quotient classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower
open DiagonalClasses (H cycles cls cls_eq exacts onH onH_cls)
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k} (f : Chain A B)

theorem actualNativeOutgoingLowerExact_succ31 (p : ℤ) (y : H B (p+1)) :
    onH (actualNativeOutgoingInclude31 f) (p+1) y = 0 ↔
      ∃ x, onH f (p+1) x=y := by
  obtain ⟨b,rfl⟩ := (exacts B (p+1)).mkQ_surjective y
  change onH (actualNativeOutgoingInclude31 f) (p+1) (cls B (p+1) b)=0 ↔
    ∃ x, onH f (p+1) x=cls B (p+1) b
  rw [actualNativeOutgoingInclude_clsZero31]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := actualNativeOutgoingInclude_detect31 f p b h
    exact ⟨cls A (p+1) a,(onH_cls f a).trans ((cls_eq _ _).mpr ha)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (exacts A (p+1)).mkQ_surjective x
    have e := (onH_cls f a).symm.trans hx
    exact actualNativeOutgoingInclude_lift31 f p a b ((cls_eq _ _).mp e)

theorem actualNativeOutgoingLowerExact31 (p : ℤ) (y : H B p) :
    onH (actualNativeOutgoingInclude31 f) p y = 0 ↔ ∃ x, onH f p x=y := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, q+1=p := ⟨p-1,by omega⟩
  exact actualNativeOutgoingLowerExact_succ31 f q y

theorem actualNativeOutgoingMiddleExact_succ31 (p : ℤ) (y : H (actualNativeOutgoingPair31 f) (p+1)) :
    actualNativeOutgoingHProj31 f (p+1) y = 0 ↔
      ∃ b, onH (actualNativeOutgoingInclude31 f) (p+1) b=y := by
  obtain ⟨x,rfl⟩ := (exacts (actualNativeOutgoingPair31 f) (p+1)).mkQ_surjective y
  change actualNativeOutgoingHProj31 f (p+1) (cls (actualNativeOutgoingPair31 f) (p+1) x)=0 ↔
    ∃ b, onH (actualNativeOutgoingInclude31 f) (p+1) b=cls (actualNativeOutgoingPair31 f) (p+1) x
  constructor
  · intro h
    rw [actualNativeOutgoingHProj_cls31] at h
    have h' : x.val.1 ∈ DiagonalEnriched.boundaries A (p+1+1) :=
      (actualNativeClsZero_iff_boundary31 (p+1+1) (actualNativeOutgoingProjectCycle31 f (p+1) x)).mp h
    obtain ⟨b,hb⟩ := actualNativeOutgoingProject_middleWitness31 f p x h'
    exact ⟨cls B (p+1) b,(onH_cls (actualNativeOutgoingInclude31 f) b).trans ((cls_eq _ _).mpr hb)⟩
  · rintro ⟨b,hb⟩
    rw [← hb]
    exact actualNativeOutgoingHProj_include31 f (p+1) b

theorem actualNativeOutgoingMiddleExact31 (p : ℤ) (y : H (actualNativeOutgoingPair31 f) p) :
    actualNativeOutgoingHProj31 f p y = 0 ↔ ∃ b, onH (actualNativeOutgoingInclude31 f) p b=y := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, q+1=p := ⟨p-1,by omega⟩
  exact actualNativeOutgoingMiddleExact_succ31 f q y

theorem actualNativeOutgoingUpperExact31 (p : ℤ) (y : H A (p+1)) :
    onH f (p+1) y=0 ↔ ∃ x, actualNativeOutgoingHProj31 f p x=y := by
  obtain ⟨a,rfl⟩ := (exacts A (p+1)).mkQ_surjective y
  change onH f (p+1) (cls A (p+1) a)=0 ↔ ∃ x, actualNativeOutgoingHProj31 f p x=cls A (p+1) a
  rw [onH_cls]
  constructor
  · intro h
    have ha : f.app (p+1) a.val ∈ DiagonalEnriched.boundaries B (p+1) :=
      (actualNativeClsZero_iff_boundary31 (p+1) (DiagonalClasses.onCycles f (p+1) a)).mp h
    obtain ⟨z,hz⟩ := actualNativeOutgoingProject_lift31 f p a ha
    exact ⟨cls (actualNativeOutgoingPair31 f) p z,(actualNativeOutgoingHProj_cls31 f p z).trans
      (congrArg (cls A (p+1)) (Subtype.ext hz))⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (exacts (actualNativeOutgoingPair31 f) p).mkQ_surjective x
    rw [actualNativeOutgoingHProj_cls31] at hx
    have he := congrArg (onH f (p+1)) hx.symm
    rw [onH_cls,onH_cls] at he
    exact he.trans ((actualNativeClsZero_iff_boundary31 (p+1)
      (DiagonalClasses.onCycles f (p+1) (actualNativeOutgoingProjectCycle31 f p z))).mpr
      (actualNativeOutgoingProject_detect31 f p z))

#print axioms actualNativeOutgoingLowerExact31
#print axioms actualNativeOutgoingMiddleExact31
#print axioms actualNativeOutgoingUpperExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
