import HigherReconstruction.PDKunneth

/-!
# Appending a single h and bounding the h-filtration

Appending h on the *right* shifts labels by −1; no extra sign appears
in d(xh)=dx·h on the associated graded. Tensoring with the next factor
uses the shifted sign, as required for d(xh y).
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

namespace Discrete

variable (A : Discrete k V)

def appendH : Discrete k V where
  C n := A.C (n+1)
  proj n := A.proj (n+1)
  image n x := A.image _ _
  onPiece := by
    intro m x hx n
    simpa using A.onPiece (show x ∈ A.C (m+1) from hx) (n+1)
  cover := by
    apply top_unique
    rw [← A.cover]
    apply iSup_le; intro i
    exact le_iSup_of_le (i-1) (by rw [sub_add_cancel])
  nonpos hn hx := A.nonpos (by omega) hx
  d := A.d
  sq := A.sq
  shift := by
    intro n x hx
    simpa using A.shift (show x ∈ A.C (n+1) from hx)

theorem sign_append (x : V) : A.appendH.sign x = -A.sign x := by
  refine A.generate (fun v => A.appendH.sign v = -A.sign v)
    (by simp) (fun _ _ p q => by simp only [map_add,p,q,neg_add]) ?_ x
  intro n v hv
  rcases le_or_gt n 0 with h|h
  · have hh : v ∈ A.appendH.C (n-1) := by change v ∈ A.C (n-1+1);simpa
    rw [A.appendH.sign_on hh,A.sign_on hv,parity_pred k h,neg_smul]
  · rw [A.nonpos h hv];simp

def Bound (q : ℕ) : Prop := ∀ n, -(q:ℤ) < n → ∀ x ∈ A.C n, x = 0

theorem bound_zero : A.Bound 0 := by
  intro n hn x hx
  exact A.nonpos (by omega) hx

variable {A}

theorem Bound.succ {q : ℕ} (h : A.Bound q) : A.appendH.Bound (q+1) := by
  intro n hn x hx
  exact h (n+1) (by omega) x hx

theorem Bound.tensor {q : ℕ} (h : A.Bound q) (B : Discrete k W) :
    (A.tensor B).Bound q := by
  intro n hn z hz
  refine A.tensor_induction B n (fun z _ => z = 0) ?_ rfl
    (fun _ _ _ _ p r => by dsimp only;rw [p,r,add_zero])
    (fun _ _ _ p => by dsimp only;rw [p,smul_zero]) z hz
  intro i j x y hij hx hy _
  change x⊗ₜ[k]y = 0
  rcases le_or_gt j 0 with hj|hj
  · rw [h i (by omega) _ hx,TensorProduct.zero_tmul]
  · rw [B.nonpos hj hy,TensorProduct.tmul_zero]

theorem Bound.dual {q : ℕ} (h : A.Bound q) {n : ℤ} (hn : -(q:ℤ) < n)
    {l : Dual k V} (hl : l ∈ A.pc.C n) : l = 0 := by
  ext x
  rw [A.pc_mem.mp hl x,h n hn _ (A.image n x),map_zero,LinearMap.zero_apply]

end Discrete

namespace Arrow

def appendH (F : Arrow A B) : Arrow A.appendH B.appendH where
  f := F.f
  graded h := F.graded h
  comm := F.comm

def Retract.appendH {F : Arrow A B} {G : Arrow B A} (h : Retract F G) :
    Retract F.appendH G.appendH where
  H := h.H
  graded hx := h.graded hx
  hom := h.hom

def Equiv.appendH {F : Arrow A B} (h : Equiv F) : Equiv F.appendH :=
  ⟨h.inv.appendH,h.left.appendH,h.right.appendH⟩

theorem Good.appendH {F : Arrow A B} (h : F.Good) : F.appendH.Good := by
  obtain ⟨e⟩ := F.equiv_of_good h
  exact e.appendH.good

#print axioms Good.appendH
#print axioms Discrete.sign_append
#print axioms Discrete.Bound.dual
end Arrow
end HigherReconstruction.PCDual

