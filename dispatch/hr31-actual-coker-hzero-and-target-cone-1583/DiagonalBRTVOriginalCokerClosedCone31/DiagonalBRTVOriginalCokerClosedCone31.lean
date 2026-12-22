import HigherReconstruction.DiagonalBRTVRaw
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! Transport the exact coker-labelled triangle along the actual Orlov
route of the original source, retaining its first-arrow class. This
does not identify the transport of an arbitrary ordinary module map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open FormalDiagonalHessian PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (exacts)
universe u w
variable {k : Type u} [Field k] [CharZero k]
    {I : Type u} [Fintype I] [DecidableEq I]
    {J : Type w} [Fintype J]
    {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
    {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

namespace BRTV.Source.Raw

variable (U : Raw A e Z K)

abbrev entryCokerMark31 (Q : Z2.Factor (P k I) A.normalized.potential) : U.singular.model.Obj :=
  U.singular.coh.atModule ((Source.presentation A e).entryCok Q)

/-- The cone-class equivalence is the one supplied by the actual route
and the three actual cokernel labels furnished by U.coker. -/
theorem entryCokerConeClass31 (nz : A.potential ≠ 0) (Q₀ Q₁ : Z2.Factor (P k I) A.normalized.potential) :
    ∃ E : U.singular.model.dg.Hom (entryCokerMark31 U Q₀) (entryCokerMark31 U Q₁) 0 ≃ₗ[k]
        (ordinary A.normalized.potential).model.dg.Hom (ULift.up Q₀) (ULift.up Q₁) 0,
      ∀ (Q₂ : Z2.Factor (P k I) A.normalized.potential) (f : U.singular.model.dg.Hom (entryCokerMark31 U Q₀) (entryCokerMark31 U Q₁) 0),
        U.singular.model.dg.ConeOverClass31 f (entryCokerMark31 U Q₂) ↔
          (ordinary A.normalized.potential).model.dg.ConeOverClass31 (E f) (ULift.up Q₂) := by
  let a := Source.regular_fibre A nz
  obtain ⟨E,hE⟩ := (U.orlov.forward a).coneOverClassEquiv31 (U.coker a Q₀) (U.coker a Q₁)
  exact ⟨E,fun Q₂ f => hE (U.coker a Q₂) f⟩

/-- A prescribed *literal* degree-zero cocycle has a transported closed
representative in the original S. The first-arrow class is retained
when passing a represented cone across the original route. -/
theorem entryCokerClosedCone31 (nz : A.potential ≠ 0) (Q₀ Q₁ : Z2.Factor (P k I) A.normalized.potential) :
    ∃ E : U.singular.model.dg.Hom (entryCokerMark31 U Q₀) (entryCokerMark31 U Q₁) 0 ≃ₗ[k]
        (ordinary A.normalized.potential).model.dg.Hom (ULift.up Q₀) (ULift.up Q₁) 0,
      (∀ f : (ordinary A.normalized.potential).model.dg.ZMap (ULift.up Q₀) (ULift.up Q₁) 0,
        ∃ z : U.singular.model.dg.ZMap (entryCokerMark31 U Q₀) (entryCokerMark31 U Q₁) 0,
          E (Table.degreeZero z) = Table.degreeZero f) ∧
      (∀ (Q₂ : Z2.Factor (P k I) A.normalized.potential)
          (z : U.singular.model.dg.ZMap (entryCokerMark31 U Q₀) (entryCokerMark31 U Q₁) 0)
          (f : (ordinary A.normalized.potential).model.dg.ZMap (ULift.up Q₀) (ULift.up Q₁) 0),
        E (Table.degreeZero z) = Table.degreeZero f →
          (Table.HasCone z (entryCokerMark31 U Q₂) ↔ Table.HasCone f (ULift.up Q₂))) := by
  obtain ⟨E,hE⟩ := entryCokerConeClass31 U nz Q₀ Q₁
  refine ⟨E,?_,?_⟩
  · intro f
    obtain ⟨z,hz⟩ := (exacts (U.singular.model.dg.hom (entryCokerMark31 U Q₀) (entryCokerMark31 U Q₁)) 0).mkQ_surjective
      (E.symm (Table.degreeZero f))
    exact ⟨z,(congrArg E hz).trans (E.apply_symm_apply _)⟩
  · intro Q₂ z f h
    have h' := hE Q₂ (Table.degreeZero z)
    rw [h] at h'
    exact (Table.coneOverClass31_hasCone z _).symm.trans
      (h'.trans (Table.coneOverClass31_hasCone f _))

#print axioms entryCokerMark31
#print axioms entryCokerConeClass31
#print axioms entryCokerClosedCone31
end BRTV.Source.Raw
end HigherReconstruction.Characteristic.K.HExt.Polar
end
