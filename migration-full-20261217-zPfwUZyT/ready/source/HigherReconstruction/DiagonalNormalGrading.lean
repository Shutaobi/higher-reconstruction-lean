import HigherReconstruction.DiagonalNormalSign
import HigherReconstruction.DiagonalNormalSquare
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

/-- Sum of the suspended internal weights. -/
def width (e : Fin n → ℤ) : ℤ := ∑ i, (e i - 1)

theorem width_cons (e : Fin n → ℤ) (p : ℤ) :
    width (Fin.cons p e : Fin (n+1) → ℤ) = p - 1 + width e := by
  simp only [width,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem width_tail (e : Fin (n+1) → ℤ) :
    width e = e 0 - 1 + width (rest e) := by rw [width,Fin.sum_univ_succ];rfl

namespace Pieces
variable (P : Pieces k A) {a b c : A} {p q r s : ℤ}
    {v : Fin n → A} {e : Fin n → ℤ}

def atoms (n : ℕ) (p : ℤ) : Set (Outer k A n) :=
  {z | ∃ (a : A) (v : Fin n → A) (b : A) (r : ℤ) (e : Fin n → ℤ) (s : ℤ),
    a ∈ P.G r ∧ (∀ i, v i ∈ P.G (e i)) ∧ b ∈ P.G s ∧
    r+width e+s=p ∧ z = term a v b}

def grade (n : ℕ) (p : ℤ) : Submodule k (Outer k A n) :=
  Submodule.span k (P.atoms n p)

theorem atom (ha : a ∈ P.G r) (hv : ∀ i, v i ∈ P.G (e i)) (hb : b ∈ P.G s)
    (h : r+width e+s=p) : term a v b ∈ P.grade n p :=
  Submodule.subset_span ⟨a,v,b,r,e,s,ha,hv,hb,h,rfl⟩

theorem byAtom {W : Type} [AddCommGroup W] [Module k W]
    (f : Outer k A n →ₗ[k] W) (Q : Submodule k W) {z : Outer k A n}
    (h : z ∈ P.grade n p)
    (on : ∀ (a : A) (v : Fin n → A) (b : A) (r : ℤ) (e : Fin n → ℤ) (s : ℤ),
      a ∈ P.G r → (∀ i, v i ∈ P.G (e i)) → b ∈ P.G s → r+width e+s=p →
      f (term a v b) ∈ Q) : f z ∈ Q := by
  suffices L : P.grade n p ≤ Q.comap f from L h
  apply Submodule.span_le.mpr
  rintro _ ⟨a,w,b,u,d,t,ha,hw,hb,he,rfl⟩
  exact on a w b u d t ha hw hb he

theorem insert_grade (ha : a ∈ P.G r) {z : Outer k A n} (h : z ∈ P.grade n p)
    (eq : r+p-1=q) : insertAt n a z ∈ P.grade (n+1) q := by
  refine P.byAtom _ _ h ?_
  intro x w y u g t hx hw hy he
  rw [insert_term]
  refine P.atom (e:=Fin.cons u g) ha ?_ hy ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hx
    · simpa only [Fin.cons_succ] using hw j
  · rw [width_cons];omega

theorem left_grade (ha : a ∈ P.G r) {z : Outer k A n} (h : z ∈ P.grade n p)
    (eq : r+p=q) : left n a z ∈ P.grade n q := by
  refine P.byAtom _ _ h ?_
  intro x w y u g t hx hw hy he
  rw [left_term]
  exact P.atom (P.times ha hx) hw hy (by omega)

theorem right_grade (ha : a ∈ P.G r) {z : Outer k A n} (h : z ∈ P.grade n p)
    (eq : p+r=q) : right n a z ∈ P.grade n q := by
  refine P.byAtom _ _ h ?_
  intro x w y u g t hx hw hy he
  rw [right_term]
  exact P.atom hx hw (P.times hy ha) (by omega)

#print axioms insert_grade
#print axioms left_grade
#print axioms right_grade
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
