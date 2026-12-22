import HigherReconstruction.D5GeoKernelZigzag

/-! The same marking removal on P₁, with the actual τ≤0 inclusion and
the projection killing lower degrees. No minimal model is fixed for a
possible equivalence between these two windows. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open HHPrimitive HHPrimitive.COS PeriodFold Periodic
open PeifferBar PeifferBar.Adjoined
universe u

variable {k : Type u} [Field k] (X : AlgebraDG k)
abbrev cutH := X.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl

theorem cut_one :
    cutH X (cls X 0 (unitCy X)) = cls (X.window (-1)) 0 (unitCy _) := by
  have h : (X.inclEquiv 0 le_rfl) (cls X.tau 0 (unitCy X.tau)) = cls X 0 (unitCy X) :=
    one_map X.incl
  rw [cutH,AlgebraDG.windowEquiv_eq,←h,LinearEquiv.symm_apply_apply]
  exact one_map (X.neg.projection (-1))

set_option maxHeartbeats 1350000 in
theorem cut_mul (x y : H X 0) :
    cutH X (multiply x y rfl) = multiply (cutH X x) (cutH X y) rfl := by
  let l := X.inclEquiv 0 le_rfl
  have h : l.symm (multiply x y rfl) = multiply (l.symm x) (l.symm y) rfl := by
    apply l.injective
    have f : ∀ a b, l (multiply a b rfl) = multiply (l a) (l b) rfl :=
      fun a b => preserves X.incl a b rfl
    rw [LinearEquiv.apply_symm_apply,f,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp only [cutH,AlgebraDG.windowEquiv_eq]
  rw [h]
  exact preserves (A:=X.tau) (L:=X.window (-1)) (X.neg.projection (-1)) (l.symm x) (l.symm y) rfl

variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
    (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
    (z : COS.Zigzag (window W) (window Z))


theorem window_one : windowH0 W (cls (window W) 0 (unitCy _)) = 1 := by
  rw [← cut_one (full W)]
  exact (fullH0_natural W _).trans (label_one W)

theorem window_mul (x y : H (window W) 0) :
    windowH0 W (multiply x y rfl) = windowH0 W x * windowH0 W y := by
  obtain ⟨u,rfl⟩ := (cutH (full W)).surjective x
  obtain ⟨v,rfl⟩ := (cutH (full W)).surjective y
  rw [← cut_mul]
  simp only [cutH,fullH0_natural,label_mul]

def windowInduced : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0 :=
  AlgEquiv.ofLinearEquiv (((windowH0 W).symm.trans (z.equiv 0)).trans (windowH0 Z))
    (by
      rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,←window_one W,
        LinearEquiv.symm_apply_apply,Graded.path_unit,window_one])
    (by
      intro a b
      obtain ⟨x,rfl⟩ := (windowH0 W).surjective a
      obtain ⟨y,rfl⟩ := (windowH0 W).surjective b
      simp only [LinearEquiv.trans_apply,←window_mul W,LinearEquiv.symm_apply_apply,
        Graded.path_mul,window_mul Z])

theorem windowInduced_at (x : H (window W) 0) :
    windowInduced W Z z (windowH0 W x) = windowH0 Z (z.equiv 0 x) := by
  change windowH0 Z (z.equiv 0 ((windowH0 W).symm (windowH0 W x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem unique_windowInduced (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
    (h : ∀ x, windowH0 Z (z.equiv 0 x) = φ (windowH0 W x)) : windowInduced W Z z = φ := by
  ext x
  obtain ⟨y,rfl⟩ := (windowH0 W).surjective x
  rw [windowInduced_at,h]

theorem unmarked_window :
    (∃ φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0, windowOver W Z φ) ↔
      Nonempty (COS.Zigzag (window W) (window Z)) := by
  constructor
  · rintro ⟨_,p,_⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    exact ⟨windowInduced W Z p,p,fun x => (windowInduced_at W Z p x).symm⟩

end First
end HigherReconstruction.D5Contact.Formal.Geometry
