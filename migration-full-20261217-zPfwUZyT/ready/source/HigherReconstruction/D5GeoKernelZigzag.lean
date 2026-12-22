import HigherReconstruction.D5GeoAdjoinedMark
import HigherReconstruction.D5GeoDGPeriod
import HigherReconstruction.D5GeoDGPath
import HigherReconstruction.PeifferPresentation

/-! A bare dg zigzag determines an honest algebra isomorphism on
the original ring labels, uniquely. In particular no H⁰ marking needs
to be added to the unmarked non-equivalence conclusion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open HHPrimitive HHPrimitive.COS PeriodFold Periodic
open PeifferBar PeifferBar.Adjoined
universe u
variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
    (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
    (z : COS.Zigzag (full W) (full Z))

theorem label_mul (x y : H (full W) 0) :
    fullH0 W (multiply x y rfl) = fullH0 W x * fullH0 W y :=
  Graded.mark_mul (adjoined W AlgEquiv.refl) x y

theorem label_one : fullH0 W (cls (full W) 0 (unitCy (full W))) = 1 :=
  (adjoined W AlgEquiv.refl).one

def induced : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0 :=
  AlgEquiv.ofLinearEquiv (((fullH0 W).symm.trans (z.equiv 0)).trans (fullH0 Z))
    (by
      rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,←label_one W,
        LinearEquiv.symm_apply_apply,Graded.path_unit,label_one])
    (by
      intro a b
      obtain ⟨x,rfl⟩ := (fullH0 W).surjective a
      obtain ⟨y,rfl⟩ := (fullH0 W).surjective b
      simp only [LinearEquiv.trans_apply,←label_mul W,LinearEquiv.symm_apply_apply,
        Graded.path_mul,label_mul Z])

theorem induced_at (x : H (full W) 0) :
    induced W Z z (fullH0 W x) = fullH0 Z (z.equiv 0 x) := by
  change fullH0 Z (z.equiv 0 ((fullH0 W).symm (fullH0 W x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem unique_induced (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
    (h : ∀ x, fullH0 Z (z.equiv 0 x) = φ (fullH0 W x)) : induced W Z z = φ := by
  ext x
  obtain ⟨y,rfl⟩ := (fullH0 W).surjective x
  rw [induced_at,h]

theorem unmarked_path :
    (∃ φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0, fullOver W Z φ) ↔
      Nonempty (COS.Zigzag (full W) (full Z)) := by
  constructor
  · rintro ⟨_,p,_⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    exact ⟨induced W Z p,p,fun x => (induced_at W Z p x).symm⟩

end First
end HigherReconstruction.D5Contact.Formal.Geometry
