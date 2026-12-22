import HigherReconstruction.HRFormsHorizons
import HigherReconstruction.HRFormsCutOps

/-! A literal change of presentation of the completed dg tensor product.
The exterior product at a fixed simplex is finite. Take that product
*before* the filtration limit and impose the MC polynomial on each cut.
This is equivalent to the existing simplex; no uniform bound on polynomial
orders and no additional inverse-limit hypothesis are needed. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
variable {k : Type} [Field k] (A : Ops k) {n m : ℕ}
set_option maxHeartbeats 540000

abbrev SectionAt (n m : ℕ) :=
  ∀ a : Fin (n+1), (A.D (-(a.val:ℤ)+1)).G m ⊗[k] ↥(piece k n a.val)

def FitsCuts (z : ∀ m, A.SectionAt n m) : Prop :=
  ∀ i j (h : i ≤ j) (a : Fin (n+1)),
    ((A.D (-(a.val:ℤ)+1)).down i j h).rTensor ↥(piece k n a.val) (z j a) = z i a

abbrev Sections (n : ℕ) := {z : (∀ m, A.SectionAt n m) // A.FitsCuts z}

/-- Reindex the compatible families exactly, not by a dimension count. -/
def exchange (n : ℕ) :
    (∀ a : Fin (n+1), (A.D (-(a.val:ℤ)+1)).Limit (piece k n a.val)) ≃ A.Sections n where
  toFun x := ⟨fun m a => (x a).val m,fun i j h a => (x a).property i j h⟩
  invFun y a := ⟨fun m => y.val m a,fun i j h => y.property i j h a⟩
  left_inv _ := rfl
  right_inv _ := rfl

def showCut (z : A.SectionAt n m) : A.AtZero m n := fun a =>
  if h : a<n+1 then (piece k n a).subtype.lTensor ((A.D (-(a:ℤ)+1)).G m) (z ⟨a,h⟩) else 0

def cutSolution (z : A.SectionAt n m) : Prop :=
  ∀ f : Fin (n+1), A.linearCut m n f.val (A.showCut z) +
    (2:k)⁻¹ • A.quadraticCut m n f.val (A.showCut z) (A.showCut z) = 0

variable [CharZero k]

def completed (n : ℕ) : A.Zero n ≃ A.Sections n :=
  (A.bounded n).trans (A.exchange n)

theorem completed_at (x : A.Zero n) (m : ℕ) (a : Fin (n+1)) :
    (A.completed n x).val m a = (x a.val).val m := rfl

theorem show_completed (x : A.Zero n) (m : ℕ) :
    A.showCut ((A.completed n x).val m) = A.slice x m := by
  funext a
  by_cases h : a<n+1
  · rw [showCut,dif_pos h]
    rfl
  · rw [showCut,dif_neg h,slice,read,A.high_slot x a (by omega),map_zero]
    rfl

theorem completed_iff (x : A.Zero n) :
    A.MC x ↔ ∀ m, A.cutSolution ((A.completed n x).val m) := by
  rw [A.finite_iff]
  constructor
  · intro hx m f
    rw [A.show_completed,A.curv_cut]
    exact congrArg (fun t : A.One n f.val => t.val m) (hx f)
  · intro hx f
    apply Subtype.ext
    funext m
    have hm := hx m f
    rw [A.show_completed,A.curv_cut] at hm
    exact hm

/-- The two MC loci on the nose, before taking components or homotopies. -/
def completedMC (n : ℕ) :
    {x : A.Zero n // A.MC x} ≃ {z : A.Sections n // ∀ m, A.cutSolution (z.val m)} :=
  (A.completed n).subtypeEquiv (A.completed_iff (n:=n))

#print axioms exchange
#print axioms completed_at
#print axioms show_completed
#print axioms completed_iff
#print axioms completedMC
end HigherReconstruction.HRForms.Ops
end
