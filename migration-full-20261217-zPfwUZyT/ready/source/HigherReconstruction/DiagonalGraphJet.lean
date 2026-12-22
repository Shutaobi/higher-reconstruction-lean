import HigherReconstruction.DiagonalEnhancementPull
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/-- The arity-zero and arity-one terms of a closed Hochschild
degree-zero cochain, with the sign of the desuspended unary term
on closed degree-zero arrows chosen so that d h = [z,-]. No centrality on H⁰ is assumed. -/
structure Jet (L : Table.{u,v,w} k S) where
  z : ∀ s : S, L.ZMap s s 0
  h : ∀ i j, (L.hom i j).X 0 →ₗ[k] (L.hom i j).X (-1)
  dh : ∀ {i j : S} (x : L.ZMap i j 0),
    (L.hom i j).d (-1) (h i j x.val) =
      L.m (zero_add 0) (z j).val x.val - L.m (zero_add 0) x.val (z i).val

namespace Jet
variable (J : L.Jet)

theorem edge (f : L.ZMap U V 0) :
    L.m (zero_add 0) (J.z V).val f.val - L.m (zero_add 0) f.val (J.z U).val ∈
      boundaries (L.hom U V) 0 := by
  exact (boundary_at (D:=L.hom U V) (n:=-1) _).mpr ⟨_,J.dh f⟩

def center : L.Center where
  val s := degreeZero (J.z s)
  natural {U V} f := by
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective f
    rw [degreeZero,degreeZero,comp_cls,comp_cls]
    exact (cls_eq _ _).mpr (J.edge x)

#print axioms edge
#print axioms center
end Jet
end Table
end HigherReconstruction.PointRecovery.Morita
end
