import HigherReconstruction.PDRetract

/-!
# A continuous inverse up to continuous homotopy, not merely an inverse on H

The chain maps and contracting operators all act on the entire weak
duals, not on the algebraic direct sums of their separate degrees.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

/-- Homotopy dH+Hd+g f=id through weakly continuous maps. -/
structure ContinuousRetract (F : Chain A.pc B.pc) (G : Chain B.pc A.pc) where
  H : Module.End k (Dual k V)
  cont : @Continuous _ _ (weak k V) (weak k V) H
  graded : ∀ {n x}, x ∈ A.pc.C n → H x ∈ A.pc.C (n-1)
  hom : ∀ x, A.pc.d (H x) + H (A.pc.d x) + G.f (F.f x) = x

structure ContinuousEquiv (F : Chain A.pc B.pc) where
  inv : Chain B.pc A.pc
  cont : @Continuous _ _ (weak k W) (weak k V) inv.f
  left : ContinuousRetract F inv
  right : ContinuousRetract inv F

theorem ContinuousRetract.onH {F : Chain A.pc B.pc} {G : Chain B.pc A.pc}
    (h : ContinuousRetract F G) (n : ℤ) :
    Function.LeftInverse ((wholeMap G).onH n) ((wholeMap F).onH n) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ l =>
    rw [Compatible.onH_mk,Compatible.onH_mk]
    symm
    rw [Submodule.Quotient.eq]
    refine ⟨h.H l.val, h.graded l.property.1, Submodule.mem_top, ?_⟩
    change l.val - G.f (F.f l.val) - A.pc.d (h.H l.val) = 0
    have hz : A.pc.d l.val = 0 := l.property.2.2
    have he := h.hom l.val
    rw [hz,map_zero,add_zero] at he
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr he.symm)

theorem ContinuousEquiv.quasi {F : Chain A.pc B.pc} (h : ContinuousEquiv F) :
    QuasiIso F :=
  fun n => ⟨(h.left.onH n).injective,(h.right.onH n).surjective⟩

def Arrow.Retract.dual {F : Arrow A B} {G : Arrow B A} (h : Arrow.Retract F G) :
    ContinuousRetract G.pc F.pc where
  H := transpose h.H
  cont := transpose_continuous _
  graded := by
    intro n l hl m hm z hz
    exact hl (m+1) (by omega) _ (h.graded hz)
  hom := by
    intro l; ext x
    change l (h.H (A.d x)) + l (A.d (h.H x)) + l (G.f (F.f x)) = l x
    rw [add_comm (l (h.H _)),← map_add,← map_add,h.hom]

def Arrow.Equiv.dual {F : Arrow A B} (h : Arrow.Equiv F) : ContinuousEquiv F.pc :=
  ⟨h.inv.pc,h.inv.pc_continuous,h.right.dual,h.left.dual⟩

theorem Arrow.Equiv.good {F : Arrow A B} (h : Arrow.Equiv F) : F.Good := h.dual.quasi

theorem ordinary_iff_continuous_equiv (T : Chain A.pc B.pc)
    (h : @Continuous _ _ (weak k V) (weak k W) T.f) :
    QuasiIso T ↔ Nonempty (ContinuousEquiv T) := by
  constructor
  · obtain ⟨F,rfl⟩ := discrete_of_continuous T h
    intro hq
    obtain ⟨e⟩ := F.equiv_of_good hq
    exact ⟨e.dual⟩
  · rintro ⟨e⟩; exact e.quasi

#print axioms ordinary_iff_continuous_equiv
#print axioms Arrow.Equiv.good
end HigherReconstruction.PCDual

