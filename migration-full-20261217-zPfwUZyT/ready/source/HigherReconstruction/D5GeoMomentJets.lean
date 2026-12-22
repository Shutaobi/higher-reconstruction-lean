import HigherReconstruction.D5GeoCompact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Passing completion to images and controlling codimension

The argument works over a finite or an infinite discrete ground field.
It only asks that small coefficients detect a finite-dimensional quotient.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
namespace Filtered

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  {F : ℕ → Submodule R X} {G : ℕ → Submodule R Y}

theorem of_surj (c : Complete F) (f : X →ₗ[R] Y) (s : Function.Surjective f)
    (fg : ∀ n, G n = (F n).map f) : Complete G := by
  classical
  intro y hy
  obtain ⟨a,ha⟩ := s (y 0)
  have d (n : ℕ) : ∃ x ∈ F n, f x=y (n+1)-y n := by
    rw [← Submodule.mem_map,← fg]; exact hy n
  choose z hz eq using d
  let x := Nat.rec (motive:=fun _ => X) a fun n w => w + z n
  have step (n) : x (n+1)-x n ∈ F n := by
    change x n + z n - x n ∈ F n
    rw [add_sub_cancel_left]; exact hz n
  have ex (n) : f (x n)=y n := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      change f (x n + z n) = _
      rw [map_add,ih,eq,add_sub_cancel]
  obtain ⟨w,hw⟩ := c x step
  refine ⟨f w,fun n => ?_⟩
  rw [fg,← ex,← map_sub]
  exact Submodule.mem_map_of_mem (hw n)

theorem of_pi {ι : Type*} (c : Complete F) :
    Complete (fun n => Submodule.pi (Set.univ : Set ι) (fun _ => F n)) := by
  intro y h
  choose t ht using fun i => c (fun n => y n i) (fun n => h n i (Set.mem_univ i))
  exact ⟨t,fun n i _ => ht i n⟩

variable {k Z : Type*} [Field k] [AddCommGroup Z] [Module k Z]
  [Algebra k R] [Module k X] [IsScalarTower k R X] [FiniteDimensional k Z]

theorem finite_kernels (n : ℕ) (j : X →ₗ[k] Z) (detect : ∀ x, j x=0 → x ∈ F n)
    (U : ℕ → Submodule R X) (h : Antitone U) (base : ∀ m, F n ≤ U m) :
    ∃ N, ∀ m, N ≤ m → U N ≤ U m := by
  classical
  let W : ℕ → Submodule k Z := fun m => (U m).restrictScalars k |>.map j
  have mono : Antitone W := fun _ _ hm => Submodule.map_mono (h hm)
  have ex : ∃ r : ℕ, ∃ m, Module.finrank k (W m) = r := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec ex
  refine ⟨N,fun m hm => ?_⟩
  have hdim : Module.finrank k (W m) = Module.finrank k (W N) :=
    le_antisymm (Submodule.finrank_mono (mono hm)) (by
      rw [hN];exact Nat.find_min' ex ⟨m,rfl⟩)
  have eq : W m = W N := Submodule.eq_of_le_of_finrank_eq (mono hm) hdim
  intro x hx
  have hw : j x ∈ W m := eq.symm ▸ (show j x ∈ W N from ⟨x,hx,rfl⟩)
  obtain ⟨y,hy,he⟩ := hw
  have p := base m (detect (x-y) (by rw [map_sub,he,sub_self]))
  simpa only [sub_add_cancel] using (U m).add_mem p hy

end Filtered
end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
