import HigherReconstruction.DiagonalDoubledProbe

/-!
# Real homogeneous maps into and out of a dual layer

The outgoing degree condition is exactly the shifted-column condition
from finite free duality. The augmentation and the powers transitions
are also maps of degree zero, not just ungraded S-linear maps.
-/
namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
variable (V : Object A (Periodic A) M p) (a : A) (U : Probe A p)

theorem split_out (n : ℤ) (f : (M × M) →ₗ[Periodic A] U.space) :
    f ∈ homPart (addAxis V a) U.obj n ↔
      f.comp (LinearMap.inl _ _ _) ∈ homPart V U.obj n ∧
      f.comp (LinearMap.inr _ _ _) ∈ homPart V U.obj (n+1) := by
  constructor
  · intro h
    constructor
    · intro m x hx
      exact h m (x,0) ⟨hx,Submodule.zero_mem _⟩
    · intro m x hx
      rw [show m+(n+1)=m+1+n by omega]
      exact h (m+1) (0,x) ⟨Submodule.zero_mem _,by
        change x ∈ V.part (m+1-1)
        rwa [add_sub_cancel_right]⟩
  · rintro ⟨h,k⟩ m x hx
    have h1 : f (x.1,0) ∈ U.obj.part (m+n) := h _ _ hx.1
    have h2 : f (0,x.2) ∈ U.obj.part (m-1+(n+1)) := k _ _ hx.2
    rw [show m-1+(n+1)=m+n by omega] at h2
    have h3 := (U.obj.part (m+n)).add_mem h1 h2
    rw [← map_add,show (x.1,0)+(0,x.2)=x by simp] at h3
    exact h3

variable {J : Type v} (x : J → A)

theorem graded_columns (s : List J) (n : ℤ)
    (f : Src (Periodic A) U.space s →ₗ[Periodic A] U.space) :
    f ∈ homPart (stage U x s).bundle.obj U.obj n ↔
      columns (fun m f => f ∈ homPart U.obj U.obj m) s n f := by
  induction s generalizing n with
  | nil => rfl
  | cons j s ih =>
    exact (split_out (stage U x s).bundle.obj (x j) U n f).trans
      (and_congr (ih n _) (ih (n+1) _))

theorem proj_part (s : List J) (n : ℤ) (z : (stage U x s).bundle.space)
    (hz : z ∈ (stage U x s).bundle.obj.part n) :
    project (Periodic A) U.space s z ∈ U.obj.part n := by
  induction s with
  | nil => exact hz
  | cons i s ih => exact ih z.1 hz.1

theorem base_smul (a : A) (m : ℤ) (z : U.space) (hz : z ∈ U.obj.part m) :
    algebraMap A (Periodic A) a • z ∈ U.obj.part m := by
  rw [IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ hz

theorem move_part (y c : J → A) (s : List J) (n : ℤ) (z : (stage U x s).bundle.space)
    (hz : z ∈ (stage U x s).bundle.obj.part n) :
    advance U.space (fun i => algebraMap A (Periodic A) (c i)) s z ∈
      (stage U y s).bundle.obj.part n := by
  induction s generalizing n with
  | nil => exact hz
  | cons i s ih =>
    refine ⟨ih n _ hz.1,?_⟩
    change algebraMap A (Periodic A) (c i) •
      (advance U.space (fun i => algebraMap A (Periodic A) (c i)) s z.2 :
        (stage U y s).bundle.space) ∈ (stage U y s).bundle.obj.part (n-1)
    exact base_smul (stage U y s).bundle (c i) _ _ (ih (n-1) _ hz.2)

#print axioms graded_columns
#print axioms proj_part
#print axioms move_part
end
end HigherReconstruction.DiagonalDualProbe
