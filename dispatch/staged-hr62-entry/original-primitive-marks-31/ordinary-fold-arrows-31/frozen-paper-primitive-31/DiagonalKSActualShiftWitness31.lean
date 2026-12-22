import HigherReconstruction.DiagonalKSUnique

/-! The manuscript's primitive comparison produces actual mutually inverse
closed classes in opposite degrees.  This file exposes their two boundary
witnesses, before the comparison-cone construction hides them. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cls cls_eq exacts)
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {U V : Probe A p}
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

theorem Through.actualShiftWitness31 {B : Type*} [Fintype B] (a : Through U V B)
    [IsLocalRing (H0 (endDG U))] [IsLocalRing (H0 (endDG V))] :
    ∃ (i j : ℤ) (e : i+j=0) (e' : j+i=0) (x : ZMap U V i) (y : ZMap V U j),
      (∃ h : (H U U).X (-1), (H U U).d (-1) h = (zcomp e' y x).val - idP U) ∧
      (∃ h : (H V V).X (-1), (H V V).d (-1) h = (zcomp e x y).val - idP V) := by
  obtain ⟨i,j,e,x,y,h,h'⟩ := a.unique
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [comp_cls,ident,cls_eq] at h h'
  have e' : j+i=0 := by omega
  exact ⟨i,j,e,e',x,y,
    (boundary_at (D := H U U) (n := (-1 : ℤ)) _).mp h,
    (boundary_at (D := H V V) (n := (-1 : ℤ)) _).mp h'⟩

#print axioms Through.actualShiftWitness31
end HigherReconstruction.PointRecovery.KS
end
