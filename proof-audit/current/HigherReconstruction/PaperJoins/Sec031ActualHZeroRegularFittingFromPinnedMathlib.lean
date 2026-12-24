import HigherReconstruction.PaperJoins.Sec031OriginalRawPrimitiveIdempotentLocalViaFitting
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Projection

/-! No extra Fitting input is needed: mathlib v4.24 already proves the
Fitting decomposition for finite-length modules. Apply that theorem to
right multiplication on the LEFT regular H⁰ module, whose finite length
is obtained from the exact finite-dimensionality and scalar tower.
The projection is multiplication by its value at the unit. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalDGA Submodule Filter
universe u v

theorem fittingRegularInputFromPinnedMathlib31 (k : Type u) [Field k] :
    FittingRegularInput31.{u,v} k := by
  intro D fd a
  let B := H0 D
  letI : FiniteDimensional k B := fd
  letI : IsScalarTower k B B := ⟨fun c x y => H0.smul_mul D c x y⟩
  letI : IsArtinian B B := isArtinian_of_tower k (inferInstance : IsArtinian k B)
  letI : IsNoetherian B B := isNoetherian_of_tower k (inferInstance : IsNoetherian k B)
  let f : Module.End B B := {
    toFun := fun x => x*a
    map_add' := fun x y => add_mul x y a
    map_smul' := fun c x => mul_assoc c x a }
  have fpow (n : ℕ) (x : B) : (f^n) x = x*a^n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply,ih]
      change (x*a)*a^n = x*a^(n+1)
      rw [pow_succ',mul_assoc]
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  let h : IsCompl (LinearMap.range (f^(n+1))) (LinearMap.ker (f^(n+1))) :=
    (hn (n+1) (Nat.le_succ n)).symm
  let p : Module.End B B := h.projection
  let e : B := p 1
  have eval (x : B) : p x = x*e := calc
    p x = p (x • (1:B)) := congrArg p (mul_one x).symm
    _ = x • p 1 := map_smul p x 1
    _ = x*e := rfl
  have hem : e ∈ LinearMap.range (f^(n+1)) := h.projection_apply_mem 1
  refine ⟨e,(eval e).symm.trans (h.projection_apply_left ⟨e,hem⟩),?_,?_⟩
  · intro he
    have hk : (1:B) ∈ LinearMap.ker (f^(n+1)) := h.projection_apply_eq_zero_iff.mp he
    exact ⟨n+1,by simpa only [fpow,one_mul] using (LinearMap.mem_ker.mp hk)⟩
  · intro he
    have hp : LinearMap.ker p = ⊥ :=
      LinearMap.ker_eq_bot.mpr (fun x y hxy => by simpa only [eval,he,mul_one] using hxy)
    have hk : LinearMap.ker (f^(n+1)) = ⊥ := h.projection_ker.symm.trans hp
    apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
    change Function.Injective f
    intro x y hxy
    apply LinearMap.ker_eq_bot.mp hk
    rw [pow_succ,Module.End.mul_apply,Module.End.mul_apply,hxy]

#print axioms fittingRegularInputFromPinnedMathlib31
end HigherReconstruction.PointRecovery.Morita.Table
end
