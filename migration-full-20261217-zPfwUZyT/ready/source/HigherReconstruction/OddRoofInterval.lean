import HigherReconstruction.OddRoofEvaluate
import HigherReconstruction.OddRoofDR

/-! Maurer–Cartan 1-simplices on the completed interval.
Writing α(t)+β(t)dt with dt on the right, |α|=1, |β|=0, the dt
equation is α'=dβ+[α,β]. The coefficients lie in the actual inverse
limit of the polynomial modules at each quotient (polynomial_limit).
No nilpotence or polynomial bound uniform across all weights is assumed. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
variable [CharZero k] {R : Module.End k (Arrays P)}

def convBr (j : Side) (p q : ℤ) (a b : ℕ → Arrays P) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), br P j p q (a i) (b (n-i))

structure MCInterval (j : Side) (M : ℤ) (f t : Arrays P) (α β : ℕ → Arrays P) : Prop where
  alpha : Adic P j M 1 α
  beta : Adic P j M 0 β
  start : α 0 = f
  finish : Reaches P j M 1 α t
  curvature : ∀ n, dAt P j 1 (α n) + (2:k)⁻¹ • convBr P j 1 1 α α n = 0
  evolution : ∀ n : ℕ, ((n:k)+1) • α (n+1) = dAt P j 0 (β n) + convBr P j 1 0 α β n

def Edge (j : Side) (M : ℤ) (f t : Arrays P) : Prop :=
  MC P j M f ∧ MC P j M t ∧ ∃ α β, MCInterval P j M f t α β

/-- The connected-component relation on MC vertices: oriented edges
are closed under reversal and finite concatenation. -/
def Joined (j : Side) (M : ℤ) (f t : Arrays P) : Prop :=
  MC P j M f ∧ MC P j M t ∧ Relation.EqvGen (Edge P j M) f t

theorem map_adic (D : DRData P j l M R) (h : Adic P j M p a₀) :
    Adic P l M p (R ∘ a₀) := by
  refine ⟨fun n => (D.linear 1).preserves (h.pos n),fun m => ?_⟩
  obtain ⟨i,hi⟩ := h.tends m
  exact ⟨i,fun n hn => (D.linear _).preserves (hi n hn)⟩

theorem map_reaches (D : DRData P j l M R) (h : Reaches P j M p a₀ t) :
    Reaches P l M p (R ∘ a₀) (R t) := by
  intro m
  obtain ⟨i,hi⟩ := h m
  refine ⟨i,fun n hn => ?_⟩
  have e := (D.linear _).preserves (hi n hn)
  rwa [map_sub,map_sum] at e

theorem map_conv {q : ℤ} (D : DRData P j l M R) (ha : Adic P j M p a₀)
    (hb : Adic P j M q b₀) (n : ℕ) :
    convBr P l p q (R ∘ a₀) (R ∘ b₀) n = R (convBr P j p q a₀ b₀ n) := by
  rw [convBr,convBr,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (D.brackets (ha.pos i) (hb.pos (n-i))).symm

theorem map_interval (D : DRData P j l M R) (h : MCInterval P j M f t a₀ b₀) :
    MCInterval P l M (R f) (R t) (R ∘ a₀) (R ∘ b₀) where
  alpha := map_adic P D h.alpha
  beta := map_adic P D h.beta
  start := by rw [Function.comp_apply,h.start]
  finish := map_reaches P D h.finish
  curvature := by
    intro n
    rw [Function.comp_apply,(D.linear 1).chain,map_conv P D h.alpha h.alpha,
      ← map_smul,← map_add,h.curvature,map_zero]
  evolution := by
    intro n
    rw [Function.comp_apply,Function.comp_apply,(D.linear 1).chain,map_conv P D h.alpha h.beta,
      ← map_smul,← map_add,h.evolution]

theorem map_edge (D : DRData P j l M R) (h : Edge P j M f t) :
    Edge P l M (R f) (R t) := by
  obtain ⟨a,b,α,β,h⟩ := h
  exact ⟨map_MC P D a,map_MC P D b,_,_,map_interval P D h⟩

theorem map_joined (D : DRData P j l M R) (h : Joined P j M f t) :
    Joined P l M (R f) (R t) := by
  refine ⟨map_MC P D h.1,map_MC P D h.2.1,?_⟩
  have e := h.2.2
  clear h
  induction e with
  | rel x y h => exact .rel _ _ (map_edge P D h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

#print axioms map_reaches
#print axioms map_conv
#print axioms map_interval
#print axioms map_joined
end Prism
end Taylor
end HigherReconstruction.OddRoof
