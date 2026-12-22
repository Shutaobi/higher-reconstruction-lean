import HigherReconstruction.HRFormsRaw
import HigherReconstruction.HRFormsCurv

/-! Ambient but degree-labelled tensors at a *single* finite cut. Each
input degree-zero and degree-one family has one component per exterior
degree. The linear and bilinear maps below are the actual curvature
polynomials before imposing the homogeneous-image restrictions. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {m n f : ℕ} (A : Ops k)
set_option maxHeartbeats 660000

abbrev Layer (m n : ℕ) (d : ℤ) := (A.D d).G m ⊗[k] Forms k n
abbrev ZL (m n f : ℕ) := A.Layer m n (-(f:ℤ)+1)
abbrev OL (m n f : ℕ) := A.Layer m n (-(f:ℤ)+1+1)
abbrev AtZero (m n : ℕ) := ∀ f, A.ZL m n f
abbrev AtOne (m n : ℕ) := ∀ f, A.OL m n f

def regrade (m n : ℕ) {d e : ℤ} (h : d=e) : A.Layer m n d →ₗ[k] A.Layer m n e := by
  subst e; exact LinearMap.id

theorem regrade_at {d e : ℤ} (h : d=e) (x : A.Gr d n) (m : ℕ) :
    A.regrade m n h (x.val m) = (A.move h x).val m := by
  subst e; rfl

def coord (m n a : ℕ) : A.AtZero m n →ₗ[k] A.ZL m n a :=
  LinearMap.proj (R:=k) (φ:=A.ZL m n) a

def horizontalCut (m n f : ℕ) : A.AtZero m n →ₗ[k] A.OL m n f :=
  ((A.δ (-(f:ℤ)) m).rTensor (Forms k n)).comp (A.coord m n f)

def verticalCut (m n : ℕ) : (f : ℕ) → A.AtZero m n →ₗ[k] A.OL m n f
  | 0 => 0
  | a+1 => (A.regrade m n (show -(a:ℤ)+1 = -((a+1:ℕ):ℤ)+1+1 by omega)).comp
      ((χ k (-(a:ℤ)) • (d k n).lTensor ((A.D (-(a:ℤ)+1)).G m)).comp
        (A.coord m n a))

def linearCut (m n f : ℕ) : A.AtZero m n →ₗ[k] A.OL m n f :=
  A.horizontalCut m n f + A.verticalCut m n f

def pairCut (m n f : ℕ) (i : Fin (f+1)) :
    A.AtZero m n →ₗ[k] A.AtZero m n →ₗ[k] A.OL m n f :=
  let a := i.val
  let b := f-i.val
  let p := -(a:ℤ)
  let q := -(b:ℤ)
  let h : (p+1)+(q+1) = -(f:ℤ)+1+1 := by dsimp [p,q,a,b]; omega
  ((rawBinary n q a (A.B p q m)).compl₁₂ (A.coord m n a) (A.coord m n b)).compr₂
    (A.regrade m n h)

def quadraticCut (m n f : ℕ) :
    A.AtZero m n →ₗ[k] A.AtZero m n →ₗ[k] A.OL m n f :=
  ∑ i : Fin (f+1), A.pairCut m n f i

def slice (x : A.Zero n) (m : ℕ) : A.AtZero m n :=
  fun a => (A.read x a).val m

theorem horizontalCut_at (x : A.Zero n) (m f : ℕ) :
    A.horizontalCut m n f (A.slice x m) = (A.horizontal x f).val m := rfl

theorem verticalCut_at (x : A.Zero n) (m f : ℕ) :
    A.verticalCut m n f (A.slice x m) = (A.vertical x f).val m := by
  cases f with
  | zero => rfl
  | succ a =>
    rw [vertical,verticalCut,LinearMap.comp_apply]
    exact A.regrade_at _ (A.unary.verticalPart (-(a:ℤ)) n (A.read x a)) m

theorem pairCut_at (x : A.Zero n) (m f : ℕ) (i : Fin (f+1)) :
    A.pairCut m n f i (A.slice x m) (A.slice x m) = (A.term x f i).val m := by
  let h : (-(i.val:ℤ)+1)+(-((f-i.val:ℕ):ℤ)+1) = -(f:ℤ)+1+1 := by omega
  rw [term,← regrade_at]
  exact congrArg (A.regrade m n h)
    (rawBinary_restrict (-((f-i.val:ℕ):ℤ)) i.val (f-i.val:ℕ)
      (A.B (-(i.val:ℤ)) (-((f-i.val:ℕ):ℤ)) m) ((x i.val).val m) ((x (f-i.val)).val m))

theorem curv_cut (x : A.Zero n) (m f : ℕ) :
    A.linearCut m n f (A.slice x m) +
    (2:k)⁻¹ • A.quadraticCut m n f (A.slice x m) (A.slice x m) =
      (A.curv x f).val m := by
  let G := A.D (-(f:ℤ)+1+1)
  change _ = project (U:=Forms k n) G.G G.down m (A.curv x f)
  simp only [linearCut,LinearMap.add_apply,horizontalCut_at,verticalCut_at,
    quadraticCut,LinearMap.sum_apply,pairCut_at,curv,map_add,map_smul,map_sum]
  rfl

#print axioms horizontalCut_at
#print axioms verticalCut_at
#print axioms pairCut_at
#print axioms curv_cut
end HigherReconstruction.HRForms.Ops
end
