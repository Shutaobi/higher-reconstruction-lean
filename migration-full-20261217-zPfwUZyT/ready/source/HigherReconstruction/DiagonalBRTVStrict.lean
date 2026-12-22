import HigherReconstruction.DiagonalBRTVUnpack
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

namespace FiniteMF
variable {f : A} (Q : FiniteMF A f) {B C : Type} [Fintype B] [Fintype C]
    (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O)

open scoped Classical

theorem odd_apply (x : (Q.real b c).space) :
    coord (Q.real b c) ((Q.real b c).obj.D x) = (Q.blocks b c).mulVec (coord (Q.real b c) x) := by
  change coord _ ((Z2.odd (Q.real b c)).val x) = _
  rw [action,(Q.framed b c).read_odd]
  rfl

theorem d₁_apply (x : (Q.real b c).obj.part (-1)) :
    Q.unpackE b c (Fold.d₁ (Q.real b c) x) = Q.d₁ (Q.unpackO b c x) := by
  apply b.equivFun.injective
  rw [Q.readE]
  change (coord _ ((Q.real b c).obj.D x.val)) ∘ Sum.inl = _
  rw [Q.odd_apply,blocks,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,zero_add]
  change (LinearMap.toMatrix c b Q.d₁).mulVec (coord _ x.val ∘ Sum.inr) = _
  rw [← Q.readO]
  exact LinearMap.toMatrix_mulVec_repr c b _ _

theorem d₀_apply (x : (Q.real b c).obj.part 0) :
    Q.unpackO b c (Fold.d₀ (Q.real b c) x) = Q.d₀ (Q.unpackE b c x) := by
  apply c.equivFun.injective
  rw [Q.readO]
  change (coord (Q.real b c) ((AddMonoidAlgebra.single (-1) (1:A) : Periodic A) •
    (Q.real b c).obj.D x.val)) ∘ Sum.inr = _
  rw [coord_period,Q.odd_apply,blocks,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,
    Matrix.zero_mulVec,add_zero]
  change (LinearMap.toMatrix b c Q.d₀).mulVec (coord _ x.val ∘ Sum.inl) = _
  rw [← Q.readE]
  exact LinearMap.toMatrix_mulVec_repr b c _ _

#print axioms d₁_apply
#print axioms d₀_apply

end FiniteMF
end Z2
end HigherReconstruction.PointRecovery.Morita
end
