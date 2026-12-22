import HigherReconstruction.DiagonalBRTVFiniteMF
import HigherReconstruction.DiagonalBRTVInflate
import HigherReconstruction.DiagonalBRTVVector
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

abbrev real := (Q.framed b c).realize

def leftRows : B ≃ Fold.Row (Q.real b c) 0 where
  toFun i := ⟨Sum.inl i,show 2*((0+(0:ℤ))/2)=0+0 by decide⟩
  invFun := by
    rintro ⟨i,h⟩
    change B ⊕ C at i
    cases i with
    | inl i => exact i
    | inr i => exact (show (2*((0+(1:ℤ))/2)=0+1) → False by decide) h |>.elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,h⟩
    change B ⊕ C at i
    cases i with
    | inl i => rfl
    | inr i => exact (show (2*((0+(1:ℤ))/2)=0+1) → False by decide) h |>.elim

def rightRows : C ≃ Fold.Row (Q.real b c) (-1) where
  toFun i := ⟨Sum.inr i,show 2*((-1+(1:ℤ))/2)= -1+1 by decide⟩
  invFun := by
    rintro ⟨i,h⟩
    change B ⊕ C at i
    cases i with
    | inl i => exact (show (2*((-1+(0:ℤ))/2)= -1+0) → False by decide) h |>.elim
    | inr i => exact i
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,h⟩
    change B ⊕ C at i
    cases i with
    | inl i => exact (show (2*((-1+(0:ℤ))/2)= -1+0) → False by decide) h |>.elim
    | inr i => rfl

#print axioms leftRows
#print axioms rightRows

end FiniteMF
end Z2
end HigherReconstruction.PointRecovery.Morita
end
