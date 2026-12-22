import HigherReconstruction.D5GeoDGPeriod
import HigherReconstruction.D5GeoGradedPair

/-!
Booth's chosen arrow is an isomorphism on nonpositive cohomology, not
in positive degrees. Transport the mark by precisely its H⁰, and the
odd piece by H⁻¹ and multiplication by the chosen degree-two period.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic
universe u
variable {K : Type u} [Field K] {A L : AlgebraDG K} {R : Type u} [Ring R] [Algebra K R]
  (b : Booth A L) (p : Period L) (m : Mark L R)
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

namespace Along

def source : Mark A R where
  label := (LinearEquiv.ofBijective (b.xi.onH 0) (b.comparison 0 le_rfl)).trans m.label
  one := by
    change m.label (b.xi.onH 0 (cls A 0 (unitCy A)))=1
    rw [one_map,m.one]
  mul x y := by
    change m.label (b.xi.onH 0 (cls A 0 (product x y rfl)))=_
    rw [← multiply_cls,preserves,Graded.mark_mul]
    rfl

theorem source_apply (x : H A 0) :
    (source b m).label x=m.label (b.xi.onH 0 x) := rfl

theorem source_inverse (a : R) :
    b.xi.onH 0 ((source b m).label.symm a)=m.label.symm a := by
  apply m.label.injective
  rw [← source_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem project_mul {i j k : ℤ} (x : H L i) (y : H L j) (e : i+j=k) :
    p.π k (multiply x y e)=p.π i x * p.π j y := by
  obtain ⟨a,rfl⟩ := cls_surj L i x
  obtain ⟨b,rfl⟩ := cls_surj L j y
  rw [multiply_cls,p.π_product]

def odd : H A (-1) ≃ₗ[K] (p.folded m).B :=
  (LinearEquiv.ofBijective (b.xi.onH (-1)) (b.comparison (-1) (by decide))).trans
    (p.project (-1))

theorem odd_apply (x : H A (-1)) :
    (odd b p m x).val=p.π (-1) (b.xi.onH (-1) x) := rfl

def shifted : H A (-1) ≃ₗ[K] H L 1 :=
  (odd b p m).trans (p.project 1).symm

theorem shifted_apply (x : H A (-1)) :
    shifted b p m x=multiply (cls L 2 p.x) (b.xi.onH (-1) x) rfl := by
  apply p.π_injective
  have e : p.π 1 (shifted b p m x)=(odd b p m x).val :=
    congrArg Subtype.val ((p.project 1).apply_symm_apply (odd b p m x))
  rw [e,odd_apply,project_mul,show p.π 2 (cls L 2 p.x)=1 from p.fold_period,one_mul]

theorem odd_left (a : R) (x : H A (-1)) :
    odd b p m (multiply ((source b m).label.symm a) x rfl) =
      (p.folded m).L a (odd b p m x) := by
  apply Subtype.ext
  change (odd b p m _).val=(p.ordinary m a)*(odd b p m x).val
  rw [odd_apply,odd_apply,preserves,project_mul,source_inverse,p.ordinary_apply]

theorem odd_right (x : H A (-1)) (a : R) :
    odd b p m (multiply x ((source b m).label.symm a) rfl) =
      (p.folded m).D a (odd b p m x) := by
  apply Subtype.ext
  change (odd b p m _).val=(odd b p m x).val*(p.ordinary m a)
  rw [odd_apply,odd_apply,preserves,project_mul,source_inverse,p.ordinary_apply]


end Along
end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
