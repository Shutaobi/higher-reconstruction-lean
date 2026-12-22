import HigherReconstruction.HHBarCharPolynomialModuleBasisRead31

/-! Generating the genuine polynomial module from its degree-zero basis vectors:
a finitely supported coefficient vector in degree n is lifted using monomial n. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Polys

universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {ι : Type w}

def polynomialModuleDegreeLift31 (n : ℕ) : (ι →₀ k) →ₗ[k] (ι →₀ _root_.Polynomial k) :=
  Finsupp.mapRange.linearMap (_root_.Polynomial.monomial n)

theorem polynomialModuleAssemble_degree31 (b : Module.Basis ι k V)
    (n : ℕ) (c : ι →₀ k) :
    polynomialModuleAssemble31 b (polynomialModuleDegreeLift31 n c) =
      PolynomialModule.single k n (Finsupp.linearCombination k b c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    have h : polynomialModuleDegreeLift31 (ι := ι) n (Finsupp.single i a) =
        Finsupp.single i (_root_.Polynomial.monomial n a) :=
      Finsupp.mapRange_single (hf := (_root_.Polynomial.monomial (R := k) n).map_zero)
    rw [h, polynomialModuleAssemble31, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, PolynomialModule.monomial_smul_single, Nat.add_zero]

theorem polynomialModuleAssemble_surjective31 (b : Module.Basis ι k V) :
    Function.Surjective (polynomialModuleAssemble31 b) := by
  intro p
  induction p using PolynomialModule.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | single n v =>
    refine ⟨polynomialModuleDegreeLift31 n (b.repr v), ?_⟩
    rw [polynomialModuleAssemble_degree31, b.linearCombination_repr]

def polynomialModuleBasis31 (b : Module.Basis ι k V) :
    Module.Basis ι (_root_.Polynomial k) (PolynomialModule k V) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective (polynomialModuleAssemble31 b)
    ⟨polynomialModuleAssemble_injective31 b, polynomialModuleAssemble_surjective31 b⟩).symm

theorem polynomialModuleBasis_apply31 (b : Module.Basis ι k V) (i : ι) :
    polynomialModuleBasis31 b i = PolynomialModule.single k 0 (b i) := by
  change polynomialModuleAssemble31 b (Finsupp.single i 1) = _
  rw [polynomialModuleAssemble31, Finsupp.linearCombination_single, one_smul]

#print axioms polynomialModuleAssemble_degree31
#print axioms polynomialModuleAssemble_surjective31
#print axioms polynomialModuleBasis_apply31
end HigherReconstruction.Characteristic.K.Polys
