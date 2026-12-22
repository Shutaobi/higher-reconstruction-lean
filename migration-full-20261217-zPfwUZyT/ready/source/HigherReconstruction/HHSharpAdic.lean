import HigherReconstruction.HHSharpInvisible

/-!
# Why no finite-order coefficient test sees the extra Laurent classes

This is a check on the hypothesis, not a weakening of it. All the finite
adic quotients of a nonzero negative layer can vanish, and its ordinary
adic completion can be zero. It is the actual module from Hⁱ, not some
presentation module, that fails separation.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
universe u

namespace Adic

variable {Z M : Type u} [CommRing Z] [AddCommGroup M] [Module Z M]
  (I : Ideal Z) (a : Z) (ha : a ∈ I) (h : ∀ y : M, ∃ x : M, a • x = y)

include h in
theorem power (n : ℕ) (y : M) : ∃ x : M, (a^n) • x = y := by
  induction n generalizing y with
  | zero => exact ⟨y, by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨z,rfl⟩ := h y
    obtain ⟨x,rfl⟩ := ih z
    exact ⟨x,by rw [pow_succ',mul_smul]⟩

include ha h in
theorem full (n : ℕ) : (I^n • ⊤ : Submodule Z M) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := power a h n y
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha n) Submodule.mem_top

abbrev Jet (Z : Type u) [CommRing Z] (I : Ideal Z) (M : Type u)
    [AddCommGroup M] [Module Z M] (n : ℕ) := M ⧸ (I^n • ⊤ : Submodule Z M)

include ha h in
theorem jet (n : ℕ) : Subsingleton (Jet Z I M n) := by
  let J : Submodule Z M := I^n • ⊤
  have e (x : M) : J.mkQ x = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [show J = ⊤ from full I a ha h n]
    trivial
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := J.mkQ_surjective x
  obtain ⟨y,rfl⟩ := J.mkQ_surjective y
  exact (e x).trans (e y).symm

include ha h in
theorem completion : Subsingleton (AdicCompletion I M) := by
  constructor
  intro x y
  exact Subtype.ext (funext fun n => (jet I a ha h n).elim _ _)

include ha h in
theorem inseparable [Nontrivial M] : ¬ IsHausdorff I M := by
  intro haus
  obtain ⟨x,hx⟩ := exists_ne (0:M)
  apply hx
  apply haus.haus
  intro n
  rw [full I a ha h n]
  exact SModEq.top

end Adic

namespace Laurent
variable (k : Type u) [Field k] (d : ℤ) (hd : 2 ≤ d)

theorem jets (i : ℤ) (ne : i ≠ 0) (n : ℕ) :
    Subsingleton (Adic.Jet (O k) (maximal k) ((presents k d hd).Graded i) n) :=
  Adic.jet (maximal k) (t k) ((maximal_iff k _).mpr (residue_t k)) (t_surj k d hd i ne) n

theorem completed (i : ℤ) (ne : i ≠ 0) :
    Subsingleton (AdicCompletion (maximal k) ((presents k d hd).Graded i)) :=
  Adic.completion (maximal k) (t k) ((maximal_iff k _).mpr (residue_t k))
    (t_surj k d hd i ne)

theorem unseparated (n : ℕ) :
    ¬ IsHausdorff (maximal k) ((presents k d hd).Graded (wt d n)) := by
  haveI := (cohomEquiv k d hd n).injective.nontrivial
  exact Adic.inseparable (maximal k) (t k) ((maximal_iff k _).mpr (residue_t k))
    (t_surj k d hd _ (wt_ne d hd n))

end Laurent
end HigherReconstruction.HHSharp
