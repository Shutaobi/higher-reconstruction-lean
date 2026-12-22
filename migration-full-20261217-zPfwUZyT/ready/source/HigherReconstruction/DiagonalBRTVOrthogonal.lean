import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVPost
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
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

namespace Detection
variable {D : Cochain.{u,v} k}

theorem boundary (h : Acyclic D) (x : D.X n) (hx : D.d n x = 0) :
    x ∈ boundaries D n := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  exact (boundary_at x).mpr (h i x hx)

theorem all_zero (h : Acyclic D) (a : DiagonalClasses.H D n) : a = 0 := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective a
  exact (Submodule.Quotient.mk_eq_zero _).mpr (boundary h x.val x.property)

theorem vanish (h : ∀ n, ∀ a : DiagonalClasses.H D n, a=0) : Acyclic D := by
  intro n x hx
  exact (boundary_at _).mp ((Submodule.Quotient.mk_eq_zero (exacts D (n+1))).mp
    (h (n+1) (cls D (n+1) ⟨x,hx⟩)))

theorem zero_left (e : i+j=n) (x : L.Hom X Y j) :
    L.comp e (0 : L.Hom Y Z i) x = 0 := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  rw [← map_zero (cls (L.hom Y Z) i),comp_cls]
  have h : L.zcomp e (0 : L.ZMap Y Z i) x = 0 := by
    apply Subtype.ext
    change L.m e (0 : (L.hom Y Z).X i) x.val = 0
    rw [map_zero,LinearMap.zero_apply]
  rw [h,map_zero]

theorem summand (e : L.GrSplit X Y i) (h : Acyclic (L.hom Y T)) :
    Acyclic (L.hom X T) := by
  obtain ⟨a,b,hb⟩ := e
  apply vanish
  intro n x
  have c := all_zero h (L.comp rfl x b)
  rw [← (unitH x).2,← hb,← L.reassocH rfl (show n + -i + i = n by omega)
    (neg_add_cancel i) (add_zero n),c,zero_left]

#print axioms summand
end Detection
end Table
end HigherReconstruction.PointRecovery.Morita
end
