import HigherReconstruction.DiagonalGradedWords

/-! # Conserving integer weights under corrected Clifford quantization -/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators DiagonalWeights
variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module (Periodic A) V]
  {U : ℤ → V → Prop} {n m : ℤ} {x y : Ext (Periodic A) V} {r s : ℕ}

variable {J M : Type*} [Fintype J] [AddCommGroup M] [Module (Periodic A) M]
    (b : Module.Basis J (Periodic A) M) (w : J → ℤ)

omit [Fintype J] in
theorem degree_one : degree b w 0 1 := by
  classical
  intro i j
  rw [Module.End.one_apply,Module.Basis.repr_self,Finsupp.single_apply]
  split
  · next h => subst j; rw [zero_add,sub_self]; exact Mono.one
  · exact Mono.zero _

theorem quantize
    (Q : Ext (Periodic A) V ≃ₗ[Periodic A] Module.End (Periodic A) M)
    (G : V → Module.End (Periodic A) M)
    (B : V → Module.Dual (Periodic A) V)
    (h₁ : Q 1 = 1)
    (hstep : ∀ v z, Q (ExteriorAlgebra.ι (Periodic A) v * z) =
      G v * Q z - Q (contract (B v) z))
    (hg : ∀ {n v}, U n v → degree b w n (G v))
    (hb : ∀ {n m v u}, U n v → U m u → Mono (n+m) (B v u))
    (hx : Form U n x) : degree b w n (Q x) := by
  suffices ∀ s : ℕ, ∀ {r n x}, Term U r n x → r≤s → degree b w n (Q x) by
    obtain ⟨r,h⟩ := hx
    exact this r h le_rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro r n x h
    induction h with
    | one => intro _; rw [h₁]; exact degree_one b w
    | zero => intro _; rw [map_zero]; exact degree.zero b w _
    | add _ _ i j => intro h; rw [map_add]; exact (i h).add (j h)
    | smul hc _ i => intro h; rw [map_smul]; exact degree.scalar hc (i h)
    | @wedge r n m x v hv hx i =>
      intro h
      rw [hstep]
      exact ((hg hv).mul (i (by omega))).sub
        (ih r (by omega) (hx.contract (B v) m (hb hv)) le_rfl)
    | more _ i => intro h; exact i (by omega)

#print axioms quantize
end
end HigherReconstruction.DiagonalWord
