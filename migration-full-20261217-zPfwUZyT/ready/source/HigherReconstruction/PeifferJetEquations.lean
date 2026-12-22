import HigherReconstruction.PeifferJetPolynomial
import HigherReconstruction.PeifferJetShape

/-! # Explicit finite equations over the original field
Two inverse tests, two quadratic tests and one transporter condition,
all in the same paired matrix chart. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)

open MvPolynomial

abbrev Row (ι : Type) := (Bool × ι) ⊕ (Bool × ι × ι) ⊕ Unit

def tests (f t : A) : Row ι → Vec ι k
  | .inl (p,i) => applyMatrix (!p) (applyMatrix p (point b (b i))) - point b (b i)
  | .inr (.inl (p,i,l)) =>
      product b (applyMatrix p (point b (b i * b l))) (applyMatrix p (point b 1)) -
      product b (applyMatrix p (point b (b i))) (applyMatrix p (point b (b l)))
  | .inr (.inr _) => applyMatrix false (point b f) - point b t

def system (f t : A) : Set (MvPolynomial (Coord ι) k) :=
  Set.range fun a : Row ι × ι => tests b f t a.1 a.2

theorem system_finite (f t : A) : (system b f t).Finite :=
  Set.finite_range _

variable {K : Type w} [Field K] {B : Type z} [CommRing B] [Algebra K B]
    (c : Module.Basis ι K B)
    (φ : k →+* K) (j : A →+* B)
    (hr : ∀ (x : A) (i : ι), c.repr (j x) i = φ (b.repr x i))
    (hb : ∀ i, j (b i) = c i)
    (z : Coord ι → K)

include hr hb in
theorem system_eval (f t : A) :
    (∀ p ∈ system b f t, eval₂Hom φ z p = 0) ↔ Valid c z (j f) (j t) := by
  have P := reads_point b c φ j hr z
  have iv (p : Bool) i :
      (∀ a, eval₂Hom φ z (tests b f t (.inl (p,i)) a) = 0) ↔
        decode c z (!p) (decode c z p (c i)) = c i := by
    simpa only [tests,Pi.sub_apply,hb] using
      (reads_eq c φ z (reads_apply c φ z (!p) (reads_apply c φ z p (P (b i)))) (P (b i)))
  have sh (p : Bool) i l :
      (∀ a, eval₂Hom φ z (tests b f t (.inr (.inl (p,i,l))) a) = 0) ↔
        decode c z p (c i * c l) * decode c z p 1 =
        decode c z p (c i) * decode c z p (c l) := by
    simpa only [tests,Pi.sub_apply,map_one,map_mul,hb] using
      (reads_eq c φ z (reads_product b c φ j hr hb z (reads_apply c φ z p (P (b i * b l))) (reads_apply c φ z p (P 1)))
        (reads_product b c φ j hr hb z (reads_apply c φ z p (P (b i))) (reads_apply c φ z p (P (b l)))))
  have tr : (∀ a, eval₂Hom φ z (tests b f t (.inr (.inr ())) a) = 0) ↔
      decode c z false (j f) = j t :=
    reads_eq c φ z (reads_apply c φ z false (P f)) (P t)
  constructor
  · intro h
    have all (r : Row ι) (a : ι) : eval₂Hom φ z (tests b f t r a) = 0 :=
      h _ ⟨(r,a),rfl⟩
    exact ⟨fun p i => (iv p i).mp (all _),fun p i l => (sh p i l).mp (all _),tr.mp (all _)⟩
  · rintro ⟨a,d,e⟩ _ ⟨⟨r,l⟩,rfl⟩
    rcases r with ⟨p,i⟩|⟨p,i,t'⟩|⟨⟩
    · exact (iv p i).mpr (a p i) l
    · exact (sh p i t').mpr (d p i t') l
    · exact tr.mpr e l

#print axioms system_eval
end Frame
end HigherReconstruction.ContactDescent

