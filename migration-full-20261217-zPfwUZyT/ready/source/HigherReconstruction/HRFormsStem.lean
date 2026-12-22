import HigherReconstruction.HRFormsAmbient
import HigherReconstruction.HRFormsPush
import HigherReconstruction.HRFormsCancel

/-! ## Mark -/
/-! The direction is a degree-one ambient tensor at the same input
cut. This allows *both* the unary and quadratic curvature to enter one
and the same linear operator so their cancellation is literal. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 160000

abbrev firstSlot (j : ℕ) (i : Fin (j+1)) : ℤ := match i.val with
  | 0 => 1
  | _+1 => 0

theorem slot_head (j : ℕ) : firstSlot j 0 = 1 := rfl
theorem slot_tail (j : ℕ) (i : Fin j) : firstSlot j i.succ = 0 := rfl

theorem firstSlot_sum (j f : ℕ) :
    (∑ i, firstSlot j i) - f = -(f:ℤ)+1 := by
  rw [Fin.sum_univ_succ]
  simp only [slot_head, slot_tail, Finset.sum_const_zero, add_zero]
  omega

#print axioms firstSlot_sum
def freeze {X : Fin (r+1) → Type} [∀ i, AddCommMonoid (X i)] [∀ i, Module k (X i)]
    {Y : Type} [AddCommMonoid Y] [Module k Y] (g : MultilinearMap k X Y)
    (z : ∀ i : Fin r, X i.succ) : X 0 →ₗ[k] Y where
  toFun x := g.curryLeft x z
  map_add' x y := by rw [map_add,MultilinearMap.add_apply]
  map_smul' a x := by rw [map_smul,MultilinearMap.smul_apply]; rfl

variable (o : Weight.Labels I)
def markInput (k : Type) [Field k] (o : Weight.Labels I) (W m n : ℕ) :
    (polyOps k o W).AtOne m n →ₗ[k] AllIn k I W m n 1 :=
  LinearMap.pi fun a : ℕ =>
    ((polyOps k o W).regrade m n (show -(a:ℤ)+1+1 = (1-a)+1 by omega)).comp
      (LinearMap.proj (R:=k) (φ:=(polyOps k o W).OL m n) a)

def baseInput (x : (polyOps k o W).Zero n) (m : ℕ) : AllIn k I W m n 0 :=
  fun a => (piece k n a).subtype.lTensor (towerIn k I W (0-a) m)
    ((transport k o W n x a).val m)

variable (T : Series P W)

#print axioms markInput
def tangentRow (m n f j : ℕ) (u : AllIn k I W m n 0) :
    AllIn k I W m n 1 →ₗ[k] OV P W m n (-(f:ℤ)+1) :=
  let G : MultilinearMap k (fun i => AllIn k I W m n (firstSlot j i))
      (OV P W m n ((∑ i, firstSlot j i)-f)) :=
    cutRow T (firstSlot j) (Nat.succ_pos j) m n f
  let F : AllIn k I W m n 1 →ₗ[k] OV P W m n ((∑ i, firstSlot j i)-f) :=
    freeze (r:=j) (k:=k) (X:=fun i => AllIn k I W m n (firstSlot j i))
      (Y:=OV P W m n ((∑ i, firstSlot j i)-f)) G
      (fun _ => u)
  (moveOutput P W m n (firstSlot_sum j f)).comp F

#print axioms tangentRow
variable [CharZero k]
def derivative (x : (polyOps k o W).Zero n) (m f j : ℕ) :
    (polyOps k o W).AtOne m n →ₗ[k] (hochOps P W).OL m n f :=
  let J : (polyOps k o W).AtOne m n →ₗ[k] OV P W m n (-(f:ℤ)+1) :=
    (tangentRow T m n f j (baseInput o x m)).comp (markInput k o W m n)
  J

#print axioms derivative
theorem derivative_at (x : (polyOps k o W).Zero n) (m f j : ℕ)
    (z : (polyOps k o W).AtOne m n) :
    derivative o T x m f j z =
      moveOutput P W m n (firstSlot_sum j f)
        (cutRow T (firstSlot j) (Nat.succ_pos j) m n f
          (Fin.cons (α:=fun i => AllIn k I W m n (firstSlot j i))
            (markInput k o W m n z) (fun _ => baseInput o x m))) := rfl

theorem derivative_high (x : (polyOps k o W).Zero n) (m f j : ℕ) (hj : m ≤ j) :
    derivative o T x m f j = 0 := by
  apply LinearMap.ext
  intro z
  rw [derivative_at,cutRow_high T _ _ (Nat.lt_succ_of_le hj),map_zero]
  rfl

#print axioms derivative_at
#print axioms derivative_high
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## Reduce -/
/-! Internal bookkeeping: the remaining obligation is coefficientwise,
at the *specific* Taylor windows and brackets, not an external curvature
statement. Summing that identity gives the exact chain rule. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 160000

def unaryTerms {A : Ops k} (x : A.Zero n) (m : ℕ) : A.AtOne m n :=
  fun f => A.linearCut m n f (A.slice x m)

def bracketTerms {A : Ops k} (x : A.Zero n) (m : ℕ) : A.AtOne m n :=
  fun f => A.quadraticCut m n f (A.slice x m) (A.slice x m)

def errorTerms {A : Ops k} (x : A.Zero n) (m : ℕ) : A.AtOne m n :=
  fun f => (A.curv x f).val m

theorem error_at {A : Ops k} (x : A.Zero n) (m : ℕ) :
    unaryTerms x m + (2:k)⁻¹ • bracketTerms x m = errorTerms x m :=
  funext fun f => A.curv_cut x m f

variable [CharZero k] (o : Weight.Labels I) (T : Series P W)

/-- This is a pending *internal* coefficient equation, not a named external input. -/
def ArityIdentity (x : (polyOps k o W).Zero n) (m f j : ℕ) : Prop :=
  let B := hochOps P W
  let F := coeff o T x m
  let H := derivative o T x m f
  B.linearCut m n f (F j) + (2:k)⁻¹ •
      (∑ s : Finset (Fin j), B.quadraticCut m n f (F s.card) (F (j-s.card))) =
    (j.choose 1:k) • H (j-1) (unaryTerms x m) +
    (j.choose 2:k) • H (j-2) (bracketTerms x m)

theorem chain_from_arities (x : (polyOps k o W).Zero n) (m f : ℕ)
    (h : ∀ j, ArityIdentity o T x m f j) :
    ((hochOps P W).curv (onForms o T x) f).val m =
      ∑ j ∈ Finset.range (2*m), (j.factorial:k)⁻¹ •
        derivative o T x m f j (errorTerms x m) := by
  rw [← Ops.curv_cut,slice_sum,← error_at]
  exact Resum.sum_projected m ((hochOps P W).linearCut m n f)
    ((hochOps P W).quadraticCut m n f) (coeff o T x m) (derivative o T x m f)
    (unaryTerms x m) (bracketTerms x m) (coeff_high o T x m)
    (derivative_high o T x m f) h

theorem mc_from_arities (x : (polyOps k o W).Zero n)
    (h : ∀ m f j, ArityIdentity o T x m f j) (hx : (polyOps k o W).MC x) :
    (hochOps P W).MC (onForms o T x) := by
  intro f
  apply Subtype.ext
  funext m
  have hz : errorTerms x m = 0 := by
    funext a
    unfold errorTerms
    rw [hx a]
    rfl
  rw [chain_from_arities o T x m f (h m f),hz]
  exact Finset.sum_eq_zero fun _ _ => by rw [map_zero,smul_zero]

#print axioms error_at
#print axioms chain_from_arities
#print axioms mc_from_arities
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
