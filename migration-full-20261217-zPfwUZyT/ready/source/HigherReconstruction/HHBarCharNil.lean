import HigherReconstruction.HHBarCharKernel
import HigherReconstruction.HHBarCharTotal
import HigherReconstruction.HHBarCharDerivation

/-!
# Exterior nilpotence for the actual Hochschild adjoint

The sole general Gerstenhaber input concerns the cup product and
the ordinary signed derivation rules, not any nilpotence, dimension,
or filtration claim about the Hochschild cohomology groups.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace AlgebraBar
open Omitted
attribute [local instance] allAdd allGroup allModule

variable (B : AlgebraBar k g) {I : Type*}

def parity : Module.End k B.Total :=
  DirectSum.toModule k ℤ B.Total fun p => (-koszulSign k p) • B.inj p

theorem parity_inj (x : B.HH p) :
    B.parity (B.inj p x) = (-koszulSign k p) • B.inj p x := by
  unfold parity inj
  rw [DirectSum.toModule_lof]; rfl

def oddClass (w : B.cycles 0) : B.Total := B.inj 0 (B.cls 0 w)

theorem odd_sign (w : B.cycles 0) : B.parity (B.oddClass w) = -B.oddClass w := by
  rw [oddClass,parity_inj,sign_zero,neg_one_smul]

def Strict {p : ℤ} (z : B.cycles p) : Prop := ∃ v : Letters k A, z.val = put g p v

theorem strict_lie {w z : B.cycles 0} (hw : B.Strict w) (hz : B.Strict z) :
    B.lie (B.oddClass w) (B.oddClass z) = 0 := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨y,hy⟩ := hz
  rw [oddClass,oddClass,lie_inj,B.strict_constants hx hy,map_zero]

def Cubic (μ : B.Total →ₗ[k] B.Total →ₗ[k] B.Total)
    (e : I → B.cycles 0) (w : B.cycles 0) : Prop :=
  B.oddClass w ∈ F (times μ fun i => B.oddClass (e i)) 3

theorem ad_nilpotent [CharZero k] [Fintype I]
    {μ : B.Total →ₗ[k] B.Total →ₗ[k] B.Total} (G : Gerstenhaber μ B.lie B.parity)
    (e : I → B.cycles 0) (he : ∀ i, B.Strict (e i)) (w : B.cycles 0) (hw : B.Strict w)
    (cubic : B.Cubic μ e w) (z : B.HH p) (n : ℕ) (size : Fintype.card I < n*2) :
    (⇑(B.ad w p))^[n] z = 0 := by
  have t := G.nil (fun i => B.odd_sign (e i)) (B.odd_sign w) cubic
    (fun i => B.strict_lie hw (he i)) (B.inj p z) n size
  apply B.inj_injective p
  rw [map_zero,← lie_iterate]
  exact t

#print axioms strict_lie
#print axioms ad_nilpotent
end AlgebraBar
end HigherReconstruction.Characteristic
