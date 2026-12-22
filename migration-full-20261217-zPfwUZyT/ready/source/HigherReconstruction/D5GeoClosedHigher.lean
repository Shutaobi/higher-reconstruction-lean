import HigherReconstruction.D5GeoBack

/-!
# Closed image with a prescribed filtration bound on the source

Strengthen the Mittag-Leffler lemma: compatible lifting may start at any
finite depth, not just depth zero. This preserves strict improvement of
the order after projecting a commutator to the reversed corners.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Filtered
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  {F : ℕ → Submodule R X} {G : ℕ → Submodule R Y} {f : X →ₗ[R] Y} {y : Y}

theorem bounded_image (complete : Complete F) (small : Small F)
    (aF : Antitone F) (aG : Antitone G) (sep : ∀ z, (∀ n, z ∈ G n) → z=0)
    (filt : ∀ n x, x ∈ F n → f x ∈ G n)
    (k : ℕ) (ap : ∀ n, ∃ z ∈ F k, f z-y ∈ G n) : ∃ x ∈ F k, f x=y := by
  classical
  let H (n : ℕ) := F (n+k)
  have sm : Small H := fun n => small (n+k)
  have g : Good H G f y 0 0 := by
    intro m
    obtain ⟨z,hz,h⟩ := ap m
    exact ⟨z,h,by simpa [H] using hz⟩
  let step (n : ℕ) (z : {z // Good H G f y n z}) := Classical.choose (liftStep sm aG z.property)
  have data (n) (z : {z // Good H G f y n z}) :
      Good H G f y (n+1) (step n z) ∧ step n z-z.val ∈ H n :=
    Classical.choose_spec (liftStep sm aG z.property)
  let u : ∀ n, {z // Good H G f y n z} :=
    Nat.rec ⟨0,g⟩ (fun n z => ⟨step n z,(data n z).1⟩)
  have su (n : ℕ) : (u (n+1)).val - (u n).val ∈ H n := (data n (u n)).2
  have u0 : (u 0).val = 0 := rfl
  have uk : (u k).val ∈ F k := by
    have t := stable (F:=H) (fun _ _ h => aF (Nat.add_le_add_right h k))
      (x:=fun n => (u n).val) su (Nat.zero_le k)
    simpa only [H,u0,sub_zero,zero_add] using t
  obtain ⟨x,hx⟩ := complete (fun n => (u n).val)
    (fun n => aF (Nat.le_add_right n k) (su n))
  refine ⟨x,by simpa using (F k).add_mem (hx k) uk,sub_eq_zero.mp (sep _ ?_)⟩
  intro n
  obtain ⟨z,hz,he⟩ := (u n).property n
  have d : x-z ∈ F n := by
    simpa only [sub_sub_sub_cancel_right] using
      (F n).sub_mem (hx n) (aF (Nat.le_add_right n k) he)
  have e := filt n _ d
  rw [map_sub] at e
  simpa only [sub_add_sub_cancel] using (G n).add_mem e hz
end Filtered

namespace Disk
open GenericDoubleRoot Singular Filtered

variable {K : Type*} [Field K] {a : Weyl.Vec (Base K)} {ι : Type*} [Fintype ι]

theorem bounded_map (f : (ι → P K) →ₗ[Base K] Space a)
    (filtered : ∀ n x, (∀ i, x i ∈ F K n) → f x ∈ depth a n)
    (k : ℕ) (y : Space a) (ap : ∀ n, ∃ z ∈ tuple ι K k, f z-y ∈ depth a n) :
    ∃ z ∈ tuple ι K k, f z=y :=
  bounded_image (of_pi complete_paths) (small ι)
    (fun _ _ h _ hx i _ => F_anti h (hx i trivial))
    (antitone _ _) (closed_zero _ _) (fun n x hx => filtered n x fun i => hx i trivial) k ap


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
