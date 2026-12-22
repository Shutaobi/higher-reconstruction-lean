import HigherReconstruction.DiagonalAcyclic
import Mathlib.Algebra.Module.Projective

/-! One descending homotopy equation on the original cochain carriers.
Only the source term in the new degree is projective. -/

namespace HigherReconstruction.DiagonalTower

open DiagonalEnriched (Acyclic)

universe u v

theorem projectiveChainToAcyclic_descendRow31
    {R : Type u} [CommRing R] {P C : Cochain.{u, v} R}
    (f : Chain P C) (hC : Acyclic C) (n : ℤ)
    (hp : Module.Projective R (P.X (n + 1)))
    (h₁ : P.X (n + 1 + 1) →ₗ[R] C.X (n + 1))
    (h₂ : P.X (n + 1 + 1 + 1) →ₗ[R] C.X (n + 1 + 1))
    (hNext : ∀ x : P.X (n + 1 + 1),
      f.app (n + 1 + 1) x = C.d (n + 1) (h₁ x) + h₂ (P.d (n + 1 + 1) x)) :
    ∃ h₀ : P.X (n + 1) →ₗ[R] C.X n,
      ∀ x : P.X (n + 1),
        f.app (n + 1) x = C.d n (h₀ x) + h₁ (P.d (n + 1) x) := by
  letI : Module.Projective R (P.X (n + 1)) := hp
  let Z : Submodule R (C.X (n + 1)) := LinearMap.ker (C.d (n + 1))
  let residual : P.X (n + 1) →ₗ[R] C.X (n + 1) :=
    f.app (n + 1) - h₁.comp (P.d (n + 1))
  have hCycle (x : P.X (n + 1)) : C.d (n + 1) (residual x) = 0 := by
    change C.d (n + 1) (f.app (n + 1) x - h₁ (P.d (n + 1) x)) = 0
    rw [map_sub, f.comm (n + 1) x, hNext (P.d (n + 1) x), P.dd (n + 1) x,
      map_zero, add_zero, sub_self]
  let z : P.X (n + 1) →ₗ[R] Z :=
    residual.codRestrict Z (fun x => LinearMap.mem_ker.mpr (hCycle x))
  let dToZ : C.X n →ₗ[R] Z :=
    (C.d n).codRestrict Z (fun x => LinearMap.mem_ker.mpr (C.dd n x))
  have hOnto : Function.Surjective dToZ := by
    intro a
    have ha : C.d (n + 1) a.val = 0 := LinearMap.mem_ker.mp a.property
    obtain ⟨y, hy⟩ := hC n a.val ha
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨h₀, hLift⟩ := Module.projective_lifting_property dToZ z hOnto
  refine ⟨h₀, ?_⟩
  intro x
  have hValue : C.d n (h₀ x) = residual x := by
    have hAt : dToZ (h₀ x) = z x := DFunLike.congr_fun hLift x
    exact congrArg (fun a : Z => a.val) hAt
  calc
    f.app (n + 1) x = residual x + h₁ (P.d (n + 1) x) :=
      (sub_add_cancel (f.app (n + 1) x) (h₁ (P.d (n + 1) x))).symm
    _ = C.d n (h₀ x) + h₁ (P.d (n + 1) x) :=
      congrArg (fun y : C.X (n + 1) => y + h₁ (P.d (n + 1) x)) hValue.symm

#print axioms projectiveChainToAcyclic_descendRow31

end HigherReconstruction.DiagonalTower
