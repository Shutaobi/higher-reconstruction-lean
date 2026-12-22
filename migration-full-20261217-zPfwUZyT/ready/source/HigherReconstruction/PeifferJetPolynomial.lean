import HigherReconstruction.PeifferJetMatrix
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Universal coordinate formulas
The same polynomials over k describe the images of all source
vectors after a change of scalars. This avoids choosing unrelated
field-dependent matrix representatives of the jets. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)

open MvPolynomial

abbrev Vec (ι k : Type*) [Field k] := ι → MvPolynomial (Bool × ι × ι) k

def point (x : A) : Vec ι k := fun i => C (b.repr x i)
def applyMatrix (p : Bool) (v : Vec ι k) : Vec ι k :=
  fun i => ∑ t, v t * X (p,i,t)
def product (v w : Vec ι k) : Vec ι k :=
  fun i => ∑ t, ∑ l, v t * w l * C (b.repr (b t*b l) i)

variable {K : Type w} [Field K] {B : Type z} [CommRing B] [Algebra K B]
    (c : Module.Basis ι K B)
    (φ : k →+* K) (j : A →+* B)
    (hr : ∀ (x : A) (i : ι), c.repr (j x) i = φ (b.repr x i))
    (hb : ∀ i, j (b i) = c i)
    (z : Coord ι → K)

def Reads (v : Vec ι k) (x : B) : Prop :=
  ∀ i, eval₂Hom φ z (v i) = c.repr x i

include hr in
omit [Fintype ι] in
theorem reads_point (x : A) : Reads c φ z (point b x) (j x) := by
  intro i
  rw [point,eval₂Hom_C,hr]

theorem reads_apply {v : Vec ι k} {x : B} (p : Bool) (h : Reads c φ z v x) :
    Reads c φ z (applyMatrix p v) (decode c z p x) := by
  intro i
  unfold Reads at h
  rw [repr_decode]
  simp only [applyMatrix,map_sum,map_mul,eval₂Hom_X',h]

include hr hb in
theorem reads_product {v w : Vec ι k} {x y : B}
    (h : Reads c φ z v x) (e : Reads c φ z w y) :
    Reads c φ z (product b v w) (x*y) := by
  intro i
  unfold Reads at h e
  rw [repr_mul c]
  have ht (t l : ι) : φ (b.repr (b t * b l) i) = c.repr (c t * c l) i := by
    rw [← hr,map_mul,hb,hb]
  simp only [product,map_sum,map_mul,eval₂Hom_C,h,e,ht]

omit [Fintype ι] in
theorem reads_eq {v w : Vec ι k} {x y : B} (h : Reads c φ z v x) (e : Reads c φ z w y) :
    (∀ i, eval₂Hom φ z (v i - w i) = 0) ↔ x = y := by
  unfold Reads at h e
  simp only [map_sub,h,e,sub_eq_zero]
  exact ⟨fun l => c.repr.injective (Finsupp.ext l),fun r i => r ▸ rfl⟩

#print axioms reads_apply
#print axioms reads_product
end Frame
end HigherReconstruction.ContactDescent

