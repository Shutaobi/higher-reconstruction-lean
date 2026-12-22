import HigherReconstruction.PeifferWindow

/-! # Multiplicative inclusion of each retained summand in the actual quotient -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open PeifferLinear PeifferBridge TwoTerm HHPrimitive HHBarMap.DGSide
namespace Windows
variable {R : Type u} [Ring R] [Algebra k R] (W : GoodDGCut.Model k R)
  (h : DirectSum.IsInternal W.gr.C)


abbrev extn := W.fragment.extension

def even : W.even →ₗ[k] (first W h).T where
  toFun a := elem W h 0 ⟨a.val,a.property⟩
  map_add' a b := map_add (elem W h 0) ⟨a.val,a.property⟩ ⟨b.val,b.property⟩
  map_smul' r a := map_smul (elem W h 0) r ⟨a.val,a.property⟩

theorem even_one : even W h 1 = 1 :=
  map_one ((dg W h).neg.projCut (-1))

theorem even_mul (a b : W.even) : even W h (a*b) = even W h a * even W h b :=
  (elem_mul W h (i:=0) (j:=0) ⟨a.val,a.property⟩ ⟨b.val,b.property⟩).symm

theorem even_mem (a : W.even) : even W h a ∈ (first W h).W 0 :=
  elem_mem W h (i:=0) ⟨a.val,a.property⟩

theorem even_d (a : W.even) : (first W h).d (even W h a) = 0 := by
  change (first W h).d (elem W h 0 ⟨a.val,a.property⟩) = 0
  rw [elem_d]
  exact (congrArg (elem W h (0+1))
    (Subtype.ext (W.d_cut_zero _ a.property) : (⟨W.gr.d a.val,W.cut.shift (n:=0) a.property⟩ :
      W.cut.C (0+1)) = 0)).trans (map_zero _)

theorem even_zero (a : W.even) : even W h a = 0 ↔ a = 0 := by
  change elem W h 0 ⟨a.val,a.property⟩ = 0 ↔ _
  rw [elem_top]
  exact ⟨fun e => Subtype.ext (congrArg (fun u : W.cut.C 0 => u.val) e),fun e => by rw [e]⟩

def odd : W.fragment.D →ₗ[k] (first W h).T :=
  (LinearMap.range W.d₂).liftQ (elem W h (-1)) (fun x hx => (elem_odd W h x).mpr hx)

theorem odd_π (x : W.odd) : odd W h (W.fragment.π x) = elem W h (-1) x := rfl

theorem odd_mem (v : W.fragment.D) : odd W h v ∈ (first W h).W (-1) := by
  obtain ⟨x,rfl⟩ := W.fragment.π_surjective v
  exact elem_mem W h x

theorem odd_zero (v : W.fragment.D) : odd W h v = 0 ↔ v = 0 := by
  obtain ⟨x,rfl⟩ := W.fragment.π_surjective v
  exact (elem_odd W h x).trans (W.fragment.π_zero x).symm

theorem odd_d (v : W.fragment.D) :
    (first W h).d (odd W h v) = even W h ((extn W).bd v) := by
  obtain ⟨x,rfl⟩ := W.fragment.π_surjective v
  exact elem_d W h x

theorem odd_left (a : W.even) (v : W.fragment.D) :
    odd W h ((extn W).act.L a v) = even W h a * odd W h v := by
  obtain ⟨x,rfl⟩ := W.fragment.π_surjective v
  exact (elem_mul W h (i:=0) ⟨a.val,a.property⟩ x).symm

theorem odd_right (a : W.even) (v : W.fragment.D) :
    odd W h ((extn W).act.R a v) = odd W h v * even W h a := by
  obtain ⟨x,rfl⟩ := W.fragment.π_surjective v
  exact (elem_mul W h (j:=0) x ⟨a.val,a.property⟩).symm

theorem odd_odd (u v : W.fragment.D) : odd W h u * odd W h v = 0 := by
  obtain ⟨x,rfl⟩ := W.fragment.π_surjective u
  obtain ⟨y,rfl⟩ := W.fragment.π_surjective v
  exact (elem_mul W h x y).trans (elem_deep W h _)

def fold : W.even × W.fragment.D →ₗ[k] (first W h).T :=
  (even W h).comp (LinearMap.fst _ _ _) + (odd W h).comp (LinearMap.snd _ _ _)

theorem fold_apply (x : W.even × W.fragment.D) :
    fold W h x = even W h x.1 + odd W h x.2 := rfl

theorem fold_mul (x y : W.even × W.fragment.D) :
    fold W h (μ (extn W) x y) = fold W h x * fold W h y := by
  rw [fold_apply,fold_apply,fold_apply]
  change even W h (x.1*y.1) + odd W h ((extn W).act.L x.1 y.2 + (extn W).act.R y.1 x.2) = _
  rw [even_mul,map_add,odd_left,odd_right,add_mul,mul_add,mul_add,odd_odd,add_zero,add_assoc]

theorem fold_unit : fold W h TwoTerm.unit = 1 := by
  change even W h 1 + odd W h 0 = _
  rw [even_one,map_zero,add_zero]

private def bundle {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (f : A →ₗ[k] B) (unit : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b) : A →ₐ[k] B where
  toFun x := f x
  map_zero' := map_zero f
  map_add' := map_add f
  map_one' := unit
  map_mul' := mul
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,unit]

def alg : Total (extn W) →ₐ[k] (first W h).T :=
  bundle ((fold W h).comp (unwrap (extn W)).toLinearMap) (fold_unit W h)
    (fun x y => fold_mul W h (unwrap (extn W) x) (unwrap (extn W) y))

#print axioms odd_zero
#print axioms odd_d
#print axioms fold_mul
#print axioms alg
end Windows
end HigherReconstruction.PeifferBar

