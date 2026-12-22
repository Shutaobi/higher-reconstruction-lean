import HigherReconstruction.DiagonalKSUnique
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts)
universe u v w z
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type v} [Field k] (φ : k →+* A)

def scalarEnd (U : Probe A p) : Morphism φ (Endk φ U) (endDG U) where
  f := Chain.id _
  one := rfl
  mul _ _ _ := rfl

theorem scalar_quasi (U : Probe A p) : Quasi (scalarEnd φ U).f where
  lift _ y h := ⟨y,h,0,by rw [map_zero,add_zero];rfl⟩
  detect _ _ _ h := h

def localIso (U : Probe A p) : H0 (Endk φ U) ≃+* H0 (endDG U) :=
  H0.via (scalarEnd φ U) (scalar_quasi φ U)

theorem Through.comparison {B : Type*} [Fintype B] (a : Through U V B)
    [IsLocalRing (H0 (endDG U))] [IsLocalRing (H0 (endDG V))] :
    Nonempty (Span (Endk φ U) (Endk φ V)) := by
  obtain ⟨i,j,e,x,y,h,h'⟩ := a.unique
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [comp_cls,ident,cls_eq] at h h'
  exact ⟨coneSpan φ e x.val y.val x.property y.property h h'⟩

#print axioms scalar_quasi
#print axioms localIso
#print axioms Through.comparison
end HigherReconstruction.PointRecovery.KS
end
