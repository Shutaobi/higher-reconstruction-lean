import HigherReconstruction.D5GeoGradedMultiply

/-! The actual Zigzag.equiv family preserves the unit and every product.
The inverse steps use injectivity; the direction of the path matters. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic
universe u
variable {K : Type u} [Field K] {A B C : AlgebraDG K} {i j k : ℤ}

namespace Graded

theorem path_unit (z : Zigzag A B) :
    z.equiv 0 (cls A 0 (unitCy A))=cls B 0 (unitCy B) := by
  induction z with
  | nil => rw [Zigzag.equiv_nil];rfl
  | fwd z a ih =>
    rw [Zigzag.equiv_fwd,LinearEquiv.trans_apply,ih]
    exact one_map a.f
  | bwd z a ih =>
    rw [Zigzag.equiv_bwd,LinearEquiv.trans_apply,ih]
    apply (a.equiv 0).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (one_map a.f).symm

theorem path_mul (z : Zigzag A B) (x : H A i) (y : H A j) (e : i+j=k) :
    z.equiv k (multiply x y e)=multiply (z.equiv i x) (z.equiv j y) e := by
  induction z with
  | nil => simp only [Zigzag.equiv_nil,LinearEquiv.refl_apply]
  | fwd z a ih =>
    simp only [Zigzag.equiv_fwd,LinearEquiv.trans_apply,ih]
    exact preserves a.f _ _ _
  | bwd z a ih =>
    simp only [Zigzag.equiv_bwd,LinearEquiv.trans_apply,ih]
    apply (a.equiv k).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    exact (preserves a.f _ _ _).trans (by
      simp only [← Edge.equiv_apply,LinearEquiv.apply_symm_apply])

def path (z : Zigzag A B) : Graded A B where
  g := z.equiv
  one := path_unit z
  mul := path_mul z

theorem path_g (z : Zigzag A B) (i : ℤ) : (path z).g i = z.equiv i := rfl

variable (g : Graded A B)

def symm : Graded B A where
  g i := (g.g i).symm
  one := by rw [← g.one,LinearEquiv.symm_apply_apply]
  mul := by
    intro i j k x y e
    apply (g.g k).injective
    rw [LinearEquiv.apply_symm_apply,g.mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem symm_g (i : ℤ) : g.symm.g i = (g.g i).symm := rfl

end Graded
end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
