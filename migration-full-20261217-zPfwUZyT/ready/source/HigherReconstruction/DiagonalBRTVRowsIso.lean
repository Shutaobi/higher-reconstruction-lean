import HigherReconstruction.DiagonalBRTVIso
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {L : Table.{u,v,w} k S}

/-- An arbitrary choice of homogeneous coordinates for every arrow.
No compatibility with multiplication or differential is postulated. -/
structure RowsIso (L : Table.{u,v,w} k S) where
  X : S → S → ℤ → Type v
  [group : ∀ a b n, AddCommGroup (X a b n)]
  [module : ∀ a b n, Module k (X a b n)]
  e : ∀ a b n, (L.hom a b).X n ≃ₗ[k] X a b n

attribute [instance] RowsIso.group RowsIso.module

namespace RowsIso
variable (C : L.RowsIso)

def hom (a b : S) : Cochain.{u,v} k where
  X := C.X a b
  d n := (C.e a b (n+1)).toLinearMap.comp (((L.hom a b).d n).comp
    (C.e a b n).symm.toLinearMap)
  dd n x := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      Cochain.dd,map_zero]

def mul {a b c : S} (h : i+j=n) : C.X b c i →ₗ[k] C.X a b j →ₗ[k] C.X a c n :=
  LinearMap.mk₂ k (fun x y => C.e a c n (L.m h ((C.e b c i).symm x) ((C.e a b j).symm y)))
    (by intros;simp only [map_add,LinearMap.add_apply])
    (by intros;simp only [map_smul,LinearMap.smul_apply])
    (by intros;simp only [map_add])
    (by intros;simp only [map_smul])

theorem on_d {a b : S} (x : (L.hom a b).X n) :
    (C.hom a b).d n (C.e a b n x) = C.e a b (n+1) ((L.hom a b).d n x) := by
  simp only [hom,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem on_mul {a b c : S} (h : i+j=n) (x : (L.hom b c).X i) (y : (L.hom a b).X j) :
    C.mul h (C.e b c i x) (C.e a b j y) = C.e a c n (L.m h x y) := by
  simp only [mul,LinearMap.mk₂_apply,LinearEquiv.symm_apply_apply]

#print axioms on_d
#print axioms on_mul
end RowsIso
end Table
end HigherReconstruction.PointRecovery.Morita
end
