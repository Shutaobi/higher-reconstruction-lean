import HigherReconstruction.HHBarCharSpliceCoeff

/-! Passage from specialized polynomial path systems to their
coefficient equations over k[t]. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism K.Polys
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D}
variable [Infinite k] {r : ℕ}
set_option maxHeartbeats 900000

structure System (W : Prism.Odd D) (p : ℤ) where
  f : k → Prism.Family k A
  poly : ∀ i s v, Poly (fun t => f t i s v)
  grade : ∀ t i s {q} {v : V k A}, v ∈ Homogeneous k g q → Grade g (q+p) (f t i s v)
  scalar : ∀ t i w,
    D.d (ev (f t) i w) =
      koszulSign k (p+1) • inside W false i (ev (f t) i) w +
      koszulSign k (p+1) • Prism.front D p (f t) w - Prism.back D (f t) i w -
      t • shifted W p (f t) i w

namespace System
variable (F : System W p) (r : ℕ)

def co : Prism.Family k A := fun i js =>
  (extract k (L k A) r).comp (LinearMap.pi fun t => F.f t i js)

theorem test (i : Bool) (w : Prism.Path k A) :
    Known r (fun t => ev (F.f t) i w) (ev (F.co r) i w) :=
  ⟨F.poly _ _ _,rfl⟩

theorem co_grade (i : Bool) (js : List Bool) {v : V k A} (hv : v ∈ Homogeneous k g q) :
    Grade g (q+p) (F.co r i js v) := by
  let S : Submodule k (L k A) := Finsupp.supported k k {a : A | g a = q+p}
  have h : ∀ x : L k A, x ∈ S ↔ Grade g (q+p) x := fun _ => Finsupp.mem_supported k _
  exact (h _).mp (extract_mem (F.poly i js v) S (fun t => (h _).mpr (F.grade t i js hv)) r)

theorem co_finite (i : Bool) (w : Prism.Path k A) :
    ∃ n, ∀ r ≥ n, ev (F.co r) i w = 0 :=
  extract_finite (F.poly i (labels w) (tensor w))

theorem test_front (w : Prism.Path k A) :
    Known r (fun t => Prism.front D p (F.f t) w) (Prism.front D p (F.co r) w) := by
  cases w with
  | nil => exact Known.zero
  | cons x w =>
    rcases x with ⟨a,j⟩
    exact (F.test r j w).map (D.mul (θ g (p+1) a))

theorem test_back (i : Bool) (w : Prism.Path k A) :
    Known r (fun t => Prism.back D (F.f t) i w) (Prism.back D (F.co r) i w) := by
  cases w with
  | nil => exact Known.zero
  | cons x w =>
    exact ((F.test r i (x::w).dropLast).map (θ g 1)).map
      (D.mul.flip ((x::w).getLast (by simp)).1)

theorem test_inside (s i : Bool) (w : Prism.Path k A) :
    Known r (fun t => inside W s i (ev (F.f t) i) w) (inside W s i (ev (F.co r) i) w) :=
  inside_coeff W s i w (fun t => ev (F.f t) i) (ev (F.co r) i) (F.test r i)

theorem test_shift (i : Bool) (w : Prism.Path k A) :
    Known r (fun t => shifted W p (F.f t) i w) (shifted W p (F.co r) i w) :=
  ((F.test r i w).shear W i (stop i w)).sub ((F.test_inside r true i w).smul _)

theorem cocycle (i : Bool) (w : Prism.Path k A) :
    D.d (ev (F.co r) i w) =
      koszulSign k (p+1) • inside W false i (ev (F.co r) i) w +
      koszulSign k (p+1) • Prism.front D p (F.co r) w - Prism.back D (F.co r) i w -
      previous (fun s => shifted W p (F.co s) i w) r := by
  have h := (((F.test_inside r false i w).smul (koszulSign k (p+1))).add
    ((F.test_front r w).smul (koszulSign k (p+1)))).sub (F.test_back r i w)
  have j : Known r (fun t => t • shifted W p (F.f t) i w)
      (previous (fun s => shifted W p (F.co s) i w) r) := by
    refine ⟨(F.test_shift r i w).poly.X,?_⟩
    rw [extract_X (F.test_shift r i w).poly]
    cases r with
    | zero => rfl
    | succ n => exact (F.test_shift n i w).coeff
  exact ((F.test r i w).map D.d).coeff.symm.trans
    ((congrArg (extract k _ r) (funext fun t => F.scalar t i w)).trans (h.sub j).coeff)

#print axioms cocycle
#print axioms co_grade
#print axioms co_finite
end System
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
