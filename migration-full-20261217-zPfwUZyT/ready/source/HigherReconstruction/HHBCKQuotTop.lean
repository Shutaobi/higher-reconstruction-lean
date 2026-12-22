import HigherReconstruction.HHBCKBCLStatement
import HigherReconstruction.HHBCKPullLinear
import HigherReconstruction.HHBCKOrdinaryExt

/-! §5.3. Literal localized change of rings for the right modules, then
the degree-three dual Hom at the original ordinary quotient.
No diagonal, field root condition or semisimplicity is used here. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive HHBarMap HHArityCone Adjoined
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

variable {k Λ A : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring A] [Algebra k A]
  (q : Λ →ₐ[k] A)
  (X Y : Type u) [AddCommGroup X] [Module k X] [Module Aᵐᵒᵖ X]
  [IsScalarTower k Aᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Aᵐᵒᵖ Y]
  [IsScalarTower k Aᵐᵒᵖ Y]

def baseHom (h : Function.Surjective q) :
    letI := res q X
    letI := res q Y
    letI := tower q X
    letI := tower q Y
    (Y →ₗ[Λᵐᵒᵖ] X) ≃ₗ[k] (Y →ₗ[Aᵐᵒᵖ] X) := by
  letI := res q X
  letI := res q Y
  letI := tower q X
  letI := tower q Y
  let e : (Y →ₗ[Aᵐᵒᵖ] X) →ₗ[k] (Y →ₗ[Λᵐᵒᵖ] X) :=
    { toFun := fun f =>
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun a y => f.map_smul (AlgHom.op q a) y }
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  refine (LinearEquiv.ofBijective e ⟨?_,?_⟩).symm
  · intro f g H
    exact LinearMap.ext fun y => LinearMap.congr_fun H y
  · intro f
    let g : Y →ₗ[Aᵐᵒᵖ] X :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := by
          intro a y
          obtain ⟨b,rfl⟩ := onto_op q h a
          exact f.map_smul b y }
    exact ⟨g,LinearMap.ext fun _ => rfl⟩

#print axioms baseHom
end HigherReconstruction.PeifferBar.NCCR
end

noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HHPrimitive HHBarMap HHArityCone Adjoined
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  (D : HAdjoin.Data k Λ) [Nontrivial D.words.fragment.H0]
  (X Y : Type u) [AddCommGroup X] [Module k X] [Module D.words.fragment.H0ᵐᵒᵖ X]
  [IsScalarTower k D.words.fragment.H0ᵐᵒᵖ X] [AddCommGroup Y] [Module k Y]
  [Module D.words.fragment.H0ᵐᵒᵖ Y] [IsScalarTower k D.words.fragment.H0ᵐᵒᵖ Y]


def derivedRestriction (bcl : NativeBCL k) (i : ℤ) :
    letI := res (D.words.fragment.q) X
    letI := res (D.words.fragment.q) Y
    letI := tower (D.words.fragment.q) X
    letI := tower (D.words.fragment.q) Y
    LiteralK.Ext (presentation D) (rightAct k (D.words.fragment.H0) X) (rightAct k (D.words.fragment.H0) Y) i ≃ₗ[k]
      DerivedExt k Λ X Y i :=
  Arrow.restrictExt (BCL.over D) (rightAct k (D.words.fragment.H0) X) (rightAct k (D.words.fragment.H0) Y) i
    (Classical.choice (native_on_adjoin D bcl))

theorem direct_top [FiniteDimensional k X] [FiniteDimensional k Y]
    (bcl : NativeBCL k) (cy : RightCY k Λ) :
    Nonempty (LiteralK.Ext (presentation D) (rightAct k (D.words.fragment.H0) X) (rightAct k (D.words.fragment.H0) Y) 3 ≃ₗ[k]
      ((Y →ₗ[(D.words.fragment.H0)ᵐᵒᵖ] X) →ₗ[k] k)) := by
  letI := res (D.words.fragment.q) X
  letI := res (D.words.fragment.q) Y
  letI := tower (D.words.fragment.q) X
  letI := tower (D.words.fragment.q) Y
  obtain ⟨d⟩ := cy X Y
  let u := baseHom (D.words.fragment.q) X Y D.words.fragment.q_surjective
  exact ⟨(derivedRestriction D X Y bcl 3).trans ((ordinaryRead k Λ X Y 3).symm.trans
    (d.trans (u.arrowCongr (LinearEquiv.refl k k))))⟩

#print axioms derivedRestriction
#print axioms direct_top
end HigherReconstruction.PeifferBar.NCCR.BCL
end

