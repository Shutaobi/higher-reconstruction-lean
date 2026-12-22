import HigherReconstruction.HHBarCharSplicePolynomial
import HigherReconstruction.HHBarCharProbes

/-! Transport through each signed face commutes with extraction
in a fixed degree. Only polynomial paths enter this argument. -/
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

structure Known (r : ℕ) (f : k → L k A) (x : L k A) : Prop where
  poly : Poly f
  coeff : extract k (L k A) r f = x

namespace Known
variable {a b : k → L k A} {x y : L k A}

theorem zero : Known (k:=k) (A:=A) r (fun _ => 0) 0 :=
  ⟨Poly.zero,map_zero _⟩

theorem add (h : Known r a x) (j : Known r b y) :
    Known r (fun t => a t + b t) (x+y) :=
  ⟨h.poly.add j.poly,(map_add _ a b).trans (congrArg₂ (·+·) h.coeff j.coeff)⟩

theorem sub (h : Known r a x) (j : Known r b y) :
    Known r (fun t => a t - b t) (x-y) :=
  ⟨h.poly.sub j.poly,(map_sub _ a b).trans (congrArg₂ (·-·) h.coeff j.coeff)⟩

theorem neg (h : Known r a x) : Known r (fun t => -a t) (-x) :=
  ⟨h.poly.neg,(map_neg _ a).trans (congrArg Neg.neg h.coeff)⟩

theorem map (h : Known r a x) (F : L k A →ₗ[k] L k A) :
    Known r (fun t => F (a t)) (F x) :=
  ⟨poly_map F h.poly,(extract_map F h.poly r).trans (congrArg F h.coeff)⟩

theorem smul (h : Known r a x) (c : k) : Known r (fun t => c • a t) (c • x) :=
  h.map (c • LinearMap.id)

theorem shear (h : Known r a x) (W : Prism.Odd D) (i j : Bool) :
    Known r (fun t => W.shear i j (a t)) (W.shear i j x) :=
  (h.map (D.mul (W.active i))).sub ((h.map (θ g 1)).map (D.mul.flip (W.active j)))

end Known

theorem inside_coeff (W : Prism.Odd D) (s i : Bool) (w : Prism.Path k A)
    (f : k → Prism.Path k A → L k A) (u : Prism.Path k A → L k A)
    (h : ∀ v, Known r (fun t => f t v) (u v)) :
    Known r (fun t => inside W s i (f t) w) (inside W s i u w) := by
  induction w generalizing i f u with
  | nil => exact Known.zero
  | cons x w ih =>
    rcases x with ⟨a,j⟩
    have t := ih j (fun t v => f t ((parityX g a,j)::v))
      (fun v => u ((parityX g a,j)::v)) (fun v => h _)
    simp only [inside_cons]
    cases s with
    | true => exact ((h _).neg.add Known.zero).add t
    | false =>
      cases w with
      | nil => exact ((h _).neg.add Known.zero).add t
      | cons x w =>
        rcases x with ⟨b,l⟩
        exact ((h _).neg.add (h _)).add t

#print axioms inside_coeff
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
