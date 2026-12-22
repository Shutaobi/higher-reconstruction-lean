import HigherReconstruction.DiagonalBRTVObjects
import Mathlib.Algebra.Module.Projective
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

/-- The strict affine two-periodic presentation by finite projective
modules, before any idempotent completion or dg localization. -/
structure FiniteMF (A : Type v) [CommRing A] (f : A) where
  E : Type v
  O : Type v
  [addE : AddCommGroup E]
  [addO : AddCommGroup O]
  [modE : Module A E]
  [modO : Module A O]
  [finE : Module.Finite A E]
  [finO : Module.Finite A O]
  [projE : Module.Projective A E]
  [projO : Module.Projective A O]
  d₀ : E →ₗ[A] O
  d₁ : O →ₗ[A] E
  even : d₁.comp d₀ = f • LinearMap.id
  odd : d₀.comp d₁ = f • LinearMap.id

attribute [instance] FiniteMF.addE FiniteMF.addO FiniteMF.modE FiniteMF.modO
    FiniteMF.finE FiniteMF.finO FiniteMF.projE FiniteMF.projO

namespace FiniteMF
variable {f : A} (Q : FiniteMF A f) {B C : Type} [Fintype B] [Fintype C]

def basisShape (B C : Type) [Fintype B] [Fintype C] : Shape where
  idx := B ⊕ C
  w := Sum.elim (fun _ => 0) (fun _ => 1)

open scoped Classical in
def blocks (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O) :
    Matrix (B ⊕ C) (B ⊕ C) A :=
  Matrix.fromBlocks 0 (LinearMap.toMatrix c b Q.d₁) (LinearMap.toMatrix b c Q.d₀) 0

theorem grade (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O) :
    Q.blocks b c ∈ (basisShape B C).entries (basisShape B C) A 1 := by
  rintro (a|a) (d|d) h
  · rfl
  · exact (h (show 2*((1+0-(1:ℤ))/2)=1+0-1 by decide)).elim
  · exact (h (show 2*((1+1-(0:ℤ))/2)=1+1-0 by decide)).elim
  · rfl

open scoped Classical in
theorem square (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O) :
    Q.blocks b c * Q.blocks b c = f • (1 : Matrix (B ⊕ C) (B ⊕ C) A) := by
  rw [blocks,Matrix.fromBlocks_multiply,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,
    Q.even,Q.odd,map_smul,map_smul,LinearMap.toMatrix_id,LinearMap.toMatrix_id]
  rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_smul]
  simp

def framed (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O) : Factor A f :=
  ⟨basisShape B C,Q.blocks b c,Q.grade b c,by
    refine (Q.square b c).trans ?_
    congr 1
    have aux (d e : DecidableEq (B ⊕ C)) :
        (letI := d; (1 : Matrix (B ⊕ C) (B ⊕ C) A)) =
        (letI := e; (1 : Matrix (B ⊕ C) (B ⊕ C) A)) := by rw [Subsingleton.elim d e]
    exact aux _ _⟩

#print axioms framed
end FiniteMF

end Z2
end HigherReconstruction.PointRecovery.Morita
end
