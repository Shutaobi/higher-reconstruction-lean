import HigherReconstruction.GYMinimal
import HigherReconstruction.GYLinear

/-!
# Loop classes form the full cotangent space of every minimal presentation
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

def rad (k A : Type u) [Field k] [Ring A] [Algebra k A] : Submodule k A :=
  (Ring.jacobson A).restrictScalars k

def radTwo (k A : Type u) [Field k] [Ring A] [Algebra k A] : Submodule k (rad k A) :=
  (((Ring.jacobson A)^2).restrictScalars k).comap (rad k A).subtype

abbrev Cot (k A : Type u) [Field k] [Ring A] [Algebra k A] := (rad k A) ⧸ (radTwo k A)

def cot (k : Type u) [Field k] [Algebra k A] (x : A) (h : x ∈ Ring.jacobson A) : Cot k A :=
  (radTwo k A).mkQ ⟨x,h⟩

theorem cot_eq (x y : A) (hx : x ∈ Ring.jacobson A) (hy : y ∈ Ring.jacobson A) :
    cot k x hx = cot k y hy ↔ x-y ∈ (Ring.jacobson A)^2 := by
  rw [cot,cot,←sub_eq_zero,←map_sub]
  exact Submodule.Quotient.mk_eq_zero _

namespace MinPres
variable [Fintype J] (p : MinPres k J A)

theorem rad_letter (a : J) : p.ρ (letter k a) ∈ Ring.jacobson A :=
  (p.reflects_radical _).mpr (letter_order k a)

def linearC : (J → k) →ₗ[k] Cot k A :=
  (radTwo k A).mkQ.comp ((p.ρ.toLinearMap.comp (lin k J)).codRestrict (rad k A)
    fun t => (p.reflects_radical _).mpr (lin_van t))

theorem linearC_eval (t : J → k) :
    p.linearC t = cot k (p.ρ (lin k J t)) ((p.reflects_radical _).mpr (lin_van t)) := rfl

theorem linearC_first (x : Free k J) (hx : Van 1 x) :
    p.linearC (first k J x) = cot k (p.ρ x) ((p.reflects_radical _).mpr hx) := by
  rw [linearC_eval,eq_comm,cot_eq,←map_sub]
  exact p.map_order (linear_part hx)

theorem cot_bijective : Function.Bijective p.linearC := by
  constructor
  · intro x y h
    rw [linearC_eval,linearC_eval,cot_eq,←map_sub,p.reflects_small (le_refl 2),two_iff] at h
    have ht := h.2
    rw [map_sub,first_lin,first_lin,sub_eq_zero] at ht
    exact ht
  · intro y
    obtain ⟨⟨y,hy⟩,rfl⟩ := (radTwo k A).mkQ_surjective y
    obtain ⟨x,rfl⟩ := p.onto y
    exact ⟨first k J x,p.linearC_first x ((p.reflects_radical _).mp hy)⟩

def cotangent : (J → k) ≃ₗ[k] Cot k A := LinearEquiv.ofBijective _ p.cot_bijective

theorem cotangent_letter (a : J) :
    p.cotangent (Pi.single a 1) = cot k (p.ρ (letter k a)) (p.rad_letter a) := by
  rw [←first_letter k a]
  exact p.linearC_first _ (letter_order k a)

#print axioms cotangent
#print axioms cotangent_letter
end MinPres
end HigherReconstruction.PCDual.GZ.Jacobi
