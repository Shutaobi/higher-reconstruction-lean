import HigherReconstruction.OddRoofDRLiteralTaylorLift

/-! Preservation of the full integer grading on every output block.
This concerns the chosen Taylor matrix itself, not merely the signs of
degrees or its first coefficient. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
open Finset DiscChart TargetAction InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Bang (totalD)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 150000

section
variable {k : Type} [Field k] (G H : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]
  [∀ p, AddCommGroup (H p)] [∀ p, Module k (H p)]
  {m n : ℕ} {p : ℤ}

def componentSpace (n : ℕ) (p : ℤ) : Submodule k (Tensor (k:=k) G n) :=
  Submodule.span k {z | ∃ d : Fin n → ℤ, (∑ i, d i) = p ∧
    ∃ x : ∀ i, G (d i), z = TargetAction.pure G d x}

theorem pure_mem (d : Fin n → ℤ) (x : ∀ i, G (d i)) :
    TargetAction.pure (k:=k) G d x ∈ componentSpace G n (∑ i, d i) :=
  Submodule.subset_span ⟨d,rfl,x,rfl⟩

theorem on_letters (f : Tensor (k:=k) G n →ₗ[k] Tensor (k:=k) H m)
    (q : ℤ → ℤ)
    (h : ∀ (d : Fin n → ℤ) (x : ∀ i, G (d i)),
      f (TargetAction.pure G d x) ∈ componentSpace H m (q (∑ i, d i)))
    {z : Tensor (k:=k) G n} (hz : z ∈ componentSpace G n p) :
    f z ∈ componentSpace H m (q p) := by
  have e : componentSpace G n p ≤ (componentSpace H m (q p)).comap f := by
    apply Submodule.span_le.mpr
    rintro y ⟨d,hd,x,rfl⟩
    subst p
    exact h d x
  exact e hz
end

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n m : ℕ}
  (T : Series P W)
local notation "A" => Mixed.Grade k I W 1
local notation "D₀" => Degree P W
local notation "R₀" => (fun _ : Fin n => (1:ℤ))

theorem term_grade (d : Fin n → ℤ) (x : ∀ i, A (d i)) (c : Cut n m)
    (π : Equiv.Perm (Fin n)) :
    term T d R₀ (fun _ => le_rfl) c π (PiTensorProduct.tprod k x) ∈
      componentSpace D₀ m (∑ i, d i) := by
  let b : Fin m → ℤ := fun j => totalD (sizes c) (D d c π) j
  let y : ∀ j, D₀ (b j) := fun j =>
    Submodule.inclusion (tail_mono P (block_pos R₀ (fun _ => le_rfl) c π j))
      (Bang.rows (sizes c) (D d c π) (R R₀ c π) T (fun _ => le_rfl)
        (fun t => x (readIndex c π t)) j)
  have ht : term T d R₀ (fun _ => le_rfl) c π (PiTensorProduct.tprod k x) =
      TargetAction.pure D₀ b y := term_at T d R₀ (fun _ => le_rfl) c π x
  have hb : (∑ j, b j) = ∑ i, d i := total_degree (degree:=d) (c:=c) (π:=π)
  rw [ht,← hb]
  exact pure_mem D₀ b y

theorem assemble_grade (n m : ℕ) (p : ℤ) (z : SourcePair.S k I W 1 n)
    (hz : z ∈ componentSpace A n p) :
    Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) m z ∈ componentSpace D₀ m p := by
  refine on_letters A D₀ (Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) m)
    id ?_ hz
  intro d x
  change Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) m
    (Mixed.pureInput (fun _ => 1) d x) ∈ componentSpace D₀ m (∑ i, d i)
  rw [Mixed.assemble_at]
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun π _ =>
    Submodule.smul_mem _ _ (term_grade T d x c π)

variable [CharZero k]
theorem Taylor_grade (n m : ℕ) (p : ℤ) (z : sourceFamily k I W n)
    (hz : z.val ∈ componentSpace A n p) :
    (projection P W m (canonicalTaylor T (sourceInclude n z))).val ∈
      componentSpace D₀ m p := by
  rw [canonicalTaylor_read,TaylorCanonicalCut.F_read,SourceQuotient.invariant_factorial]
  exact Submodule.smul_mem _ ((Nat.factorial n : k)⁻¹) (assemble_grade T n m p z.val hz)

theorem Taylor_total_grade (m : ℕ) (p : ℤ) (x : sourceCarrier k I W)
    (hx : ∀ n, (x n).val ∈ componentSpace A n p) :
    (projection P W m (canonicalTaylor T x)).val ∈ componentSpace D₀ m p := by
  have hsum : (∑ n ∈ x.support, sourceInclude n (x n)) = x :=
    DirectSum.sum_support_of x
  let f := (fixed (k:=k) D₀ m).subtype.comp ((projection P W m).comp (canonicalTaylor T))
  change f x ∈ componentSpace D₀ m p
  rw [← hsum,map_sum]
  exact Submodule.sum_mem _ fun n _ => Taylor_grade T n m p (x n) (hx n)

#print axioms Taylor_total_grade
#print axioms term_grade
#print axioms assemble_grade
#print axioms Taylor_grade
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
