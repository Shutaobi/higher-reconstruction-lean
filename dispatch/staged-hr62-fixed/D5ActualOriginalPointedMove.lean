import HigherReconstruction.D5GeoCompletedChartCorners

/-! An exact marked specialization moves to an isomorphic actual
global End algebra. The original section map is conjugacy-free: it
is the literal composite F∘ins. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
open scoped TensorProduct
universe u
variable {R S U A E W : Type u} [CommRing R] [CommRing S] [CommRing U]
    [Ring A] [Ring E] [Ring W] [Algebra R A] [Algebra R E] [Algebra U S] [Algebra U W]
variable {f : Time.FibreMap R S} {ins : W →+* A}

def Pointed.moveToActualEnd (p : Pointed U f ins) (F : A ≃ₐ[R] E) :
    Pointed U f (F.toRingEquiv.toRingHom.comp ins) where
  reduction := {
    red := p.reduction.red.comp F.symm.toRingEquiv.toRingHom
    scalars := fun r => by
      change p.reduction.red (F.symm (algebraMap R E r)) = _
      rw [F.symm.commutes, p.reduction.scalars]
    onto := p.reduction.onto.comp F.symm.surjective
    kernel := fun x => by
      change p.reduction.red (F.symm x) = 0 ↔ _
      rw [p.reduction.kernel]
      constructor
      · rintro ⟨y, h⟩
        exact ⟨F y, by simpa only [map_smul, F.apply_symm_apply] using congrArg F h⟩
      · rintro ⟨y, h⟩
        exact ⟨F.symm y, by simpa only [map_smul] using congrArg F.symm h⟩ }
  original := fun x => by
    change p.reduction.red (F.symm (F (ins x))) = _
    rw [F.symm_apply_apply, p.original]

theorem Pointed.moveToActualEnd_reduction
    (p : Pointed U f ins) (F : A ≃ₐ[R] E) (x : A) :
    (p.moveToActualEnd F).reduction.red (F x) = p.reduction.red x := by
  change p.reduction.red (F.symm (F x)) = p.reduction.red x
  rw [F.symm_apply_apply]

#print axioms Pointed.moveToActualEnd
#print axioms Pointed.moveToActualEnd_reduction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
