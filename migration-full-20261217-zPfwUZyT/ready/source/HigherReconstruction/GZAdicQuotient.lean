import HigherReconstruction.GZAdicCofinal
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] (I : Ideal R)
variable (f : A →+* B) (hf : Function.Surjective f)

include hf

theorem map_mul_surj (L M : Ideal A) : Ideal.map f (L*M) = Ideal.map f L * Ideal.map f M := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change f (a*b) ∈ Ideal.map f L * Ideal.map f M
    rw [map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f ha) (Ideal.mem_map_of_mem f hb)
  · apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp ha
    obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hb
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul hx hy)

theorem map_power_surj (L : Ideal A) (n : ℕ) : Ideal.map f (L^n) = (Ideal.map f L)^n := by
  induction n with
  | zero => simp [Submodule.pow_zero,Ideal.one_eq_top,Ideal.map_top]
  | succ n ih => rw [Submodule.pow_succ,Submodule.pow_succ,map_mul_surj f hf,ih]

theorem map_radical :
    Ideal.map f (radical A) ≤ radical B := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hx
  apply TwoSidedIdeal.mem_asIdeal.mpr
  rw [TwoSidedIdeal.mem_jacobson_iff]
  intro b
  obtain ⟨y,rfl⟩ := hf b
  obtain ⟨z,hz⟩ := (TwoSidedIdeal.mem_jacobson_iff.mp (TwoSidedIdeal.mem_asIdeal.mp ha)) y
  refine ⟨f z,?_⟩
  rw [TwoSidedIdeal.mem_bot] at hz ⊢
  simpa only [map_mul,map_add,map_sub,map_one,map_zero] using congrArg f hz

theorem nilpotent_lift (ker : RingHom.ker f = jetIdeal I 1)
    {N : ℕ} (nil : (radical B)^N = ⊥) :
    (radical A)^N ≤ jetIdeal I 1 := by
  have h : Ideal.map f ((radical A)^N) = ⊥ := by
    rw [map_power_surj f hf]
    exact le_bot_iff.mp ((Ideal.pow_right_mono (map_radical f hf) N).trans nil.le)
  rw [← ker]
  exact Ideal.map_le_iff_le_comap.mp h.le

#print axioms map_radical
#print axioms nilpotent_lift
end HigherReconstruction.PCDual.GZ.AdicRadical

