import HigherReconstruction.PCQuotients
import HigherReconstruction.CompletedBarBirthLimit

/-!
# Cofinality is an equivalence on completed tensors, including topology

The diagonal sequence determines the entire family of quotient tensors.
The extension chooses a sufficiently fine common level, but the proof
shows independence from that choice at every coarser stage.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarBirthLimit
open scoped TensorProduct
universe u v w
variable {R : Type u} [CommRing R]
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {F : Basis R P} {G : Basis R M}

theorem down_self (a : Pair F G) (x : Jet a) : down (le_refl a) x = x := by
  obtain ⟨t,rfl⟩ := proj_surj a x
  exact down_proj _ _

theorem down_comp {a b c : Pair F G} (h : a ≤ b) (g : b ≤ c) (x : Jet a) :
    down g (down h x) = down (h.trans g) x := by
  obtain ⟨t,rfl⟩ := proj_surj a x
  simp only [down_proj]

variable (F G)

def diagStep (n : ℕ) : Jet (diag F G (n+1)) →ₗ[R] Jet (diag F G n) :=
  down (diag_antitone F G (Nat.le_succ n))

abbrev Diagonal := sequences (k:=R) (Y:=fun n => Jet (diag F G n)) (diagStep F G)

def toDiag : Completed F G →ₗ[R] Diagonal F G where
  toFun x := ⟨fun n => x.val (diag F G n),fun n => x.property _ _ (diag_antitone F G (Nat.le_succ n))⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem diag_coherent (x : Diagonal F G) {m n : ℕ} (h : m ≤ n) :
    down (diag_antitone F G h) (x.val n) = x.val m := by
  induction h with
  | refl => exact down_self _ _
  | @step r hr ih =>
    rw [← down_comp (diag_antitone F G (Nat.le_succ r)) (diag_antitone F G hr)]
    exact (congrArg (down (diag_antitone F G hr)) (x.property r)).trans ih

theorem well_defined (x : Diagonal F G) (a : Pair F G) {m n : ℕ}
    (h : diag F G m ≤ a) (g : diag F G n ≤ a) :
    down h (x.val m) = down g (x.val n) := by
  rw [← diag_coherent F G x (le_max_left m n),← diag_coherent F G x (le_max_right m n)]
  exact (down_comp _ _ _).trans (down_comp _ _ _).symm

def extend (x : Diagonal F G) (a : Pair F G) : Jet a :=
  down (cofinal F G a).choose_spec (x.val (cofinal F G a).choose)

theorem extend_eq (x : Diagonal F G) {a : Pair F G} {n : ℕ} (h : diag F G n ≤ a) :
    extend F G x a = down h (x.val n) := well_defined F G x a _ h

theorem extend_down (x : Diagonal F G) {a b : Pair F G} (h : a ≤ b) :
    down h (extend F G x a) = extend F G x b := by
  obtain ⟨n,hn⟩ := cofinal F G a
  rw [extend_eq F G x hn,extend_eq F G x (hn.trans h),down_comp]

theorem diag_surj : Function.Surjective (toDiag F G) := by
  intro x
  refine ⟨⟨extend F G x,fun _ _ h => extend_down F G x h⟩,Subtype.ext (funext fun n => ?_)⟩
  exact (extend_eq F G x (le_refl (diag F G n))).trans (down_self _ _)

def diagEquiv : Completed F G ≃ₗ[R] Diagonal F G :=
  LinearEquiv.ofBijective (toDiag F G)
    ⟨fun _ _ h => ext_diag F G (fun n => congrArg (fun z : Diagonal F G => z.val n) h),
      diag_surj F G⟩

theorem diagEquiv_at (x : Completed F G) (n : ℕ) :
    (diagEquiv F G x).val n = x.val (diag F G n) := rfl

theorem diagEquiv_symm_at (x : Diagonal F G) {a : Pair F G} {n : ℕ} (h : diag F G n ≤ a) :
    ((diagEquiv F G).symm x).val a = down h (x.val n) := by
  let y := (diagEquiv F G).symm x
  have hy : y.val (diag F G n) = x.val n :=
    congrArg (fun z : Diagonal F G => z.val n) ((diagEquiv F G).apply_symm_apply x)
  exact (y.property _ _ h).symm.trans (congrArg (down h) hy)

#print axioms diag_coherent
#print axioms well_defined
#print axioms diagEquiv
#print axioms diagEquiv_symm_at
end HigherReconstruction.PCTensor

