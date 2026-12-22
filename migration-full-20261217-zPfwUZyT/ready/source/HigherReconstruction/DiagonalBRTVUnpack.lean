import HigherReconstruction.DiagonalBRTVParts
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

def unpackE : (Q.real b c).obj.part 0 ≃ₗ[A] Q.E :=
  ((LinearEquiv.ofBijective (Fold.read (Q.real b c) 0) ⟨Fold.injective _ _,Fold.surjective _ _⟩).trans
    (LinearEquiv.funCongrLeft A A (Q.leftRows b c))).trans b.equivFun.symm

def unpackO : (Q.real b c).obj.part (-1) ≃ₗ[A] Q.O :=
  ((LinearEquiv.ofBijective (Fold.read (Q.real b c) (-1)) ⟨Fold.injective _ _,Fold.surjective _ _⟩).trans
    (LinearEquiv.funCongrLeft A A (Q.rightRows b c))).trans c.equivFun.symm

theorem readE (x : (Q.real b c).obj.part 0) :
    b.equivFun (Q.unpackE b c x) = coord (Q.real b c) x.val ∘ Sum.inl := by
  rw [unpackE,LinearEquiv.trans_apply,b.equivFun.apply_symm_apply]
  funext j
  exact (coord_basis x (Q.leftRows b c j)).symm

theorem readO (x : (Q.real b c).obj.part (-1)) :
    c.equivFun (Q.unpackO b c x) = coord (Q.real b c) x.val ∘ Sum.inr := by
  rw [unpackO,LinearEquiv.trans_apply,c.equivFun.apply_symm_apply]
  funext j
  exact (coord_basis x (Q.rightRows b c j)).symm

#print axioms readE
#print axioms readO

end FiniteMF
end Z2
end HigherReconstruction.PointRecovery.Morita
end
