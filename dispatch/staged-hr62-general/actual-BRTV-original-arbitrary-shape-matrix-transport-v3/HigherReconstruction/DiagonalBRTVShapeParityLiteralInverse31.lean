import HigherReconstruction.DiagonalBRTVShapeParityLiteralClosed31
import HigherReconstruction.DiagonalBRTVShapeParityMatrixComp31
import HigherReconstruction.DiagonalBRTVOriginalTableMatchOfClosedProducts31

/-! An exact change of graded coordinates gives genuinely inverse
closed even matrices in the original literal table. There is no
choice of any unrelated H⁰ representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open CategoryTheory
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {F : A}
set_option maxRecDepth 4350

structure ShapeParityFactorEquiv31 (Q T : Factor A F) where
  even : Q.size.part A 0 ≃ₗ[A] T.size.part A 0
  odd : Q.size.part A (-1) ≃ₗ[A] T.size.part A (-1)
  d₀ : T.d₀.comp even.toLinearMap = odd.toLinearMap.comp Q.d₀
  d₁ : T.d₁.comp odd.toLinearMap = even.toLinearMap.comp Q.d₁

namespace ShapeParityFactorEquiv31
variable {Q T : Factor A F} (e : ShapeParityFactorEquiv31 Q T)

theorem inverse_d₀31 : Q.d₀.comp e.even.symm.toLinearMap = e.odd.symm.toLinearMap.comp T.d₀ := by
  apply LinearMap.ext
  intro x
  apply e.odd.injective
  change e.odd (Q.d₀ (e.even.symm x)) = e.odd (e.odd.symm (T.d₀ x))
  rw [LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun e.d₀ (e.even.symm x)
  change T.d₀ (e.even (e.even.symm x)) = e.odd (Q.d₀ (e.even.symm x)) at h
  exact h.symm.trans (congrArg T.d₀ (e.even.apply_symm_apply x))

theorem inverse_d₁31 : Q.d₁.comp e.odd.symm.toLinearMap = e.even.symm.toLinearMap.comp T.d₁ := by
  apply LinearMap.ext
  intro x
  apply e.even.injective
  change e.even (Q.d₁ (e.odd.symm x)) = e.even (e.even.symm (T.d₁ x))
  rw [LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun e.d₁ (e.odd.symm x)
  change T.d₁ (e.odd (e.odd.symm x)) = e.even (Q.d₁ (e.odd.symm x)) at h
  exact h.symm.trans (congrArg T.d₁ (e.odd.apply_symm_apply x))

end ShapeParityFactorEquiv31

private abbrev shapeParityLiteralTableAt31 (φ : k →+* A) (F : A) : Table.{u,v,v+1} k (Label F) :=
  (literal φ F).dg

variable (φ : k →+* A) {Q T : Label F}
local notation "L" => shapeParityLiteralTableAt31 φ F

def shapeParityLiteralForward31 (e : ShapeParityFactorEquiv31 Q.down T.down) : (L).ZMap Q T 0 :=
  shapeParityAssembleClosed31 φ e.even.toLinearMap e.odd.toLinearMap e.d₀ e.d₁

def shapeParityLiteralBackward31 (e : ShapeParityFactorEquiv31 Q.down T.down) : (L).ZMap T Q 0 :=
  shapeParityAssembleClosed31 φ e.even.symm.toLinearMap e.odd.symm.toLinearMap e.inverse_d₀31 e.inverse_d₁31

private theorem shapeParityAssembleClosed_zcompId31
    (f0 : Q.down.size.part A 0 →ₗ[A] T.down.size.part A 0)
    (f1 : Q.down.size.part A (-1) →ₗ[A] T.down.size.part A (-1))
    (g0 : T.down.size.part A 0 →ₗ[A] Q.down.size.part A 0)
    (g1 : T.down.size.part A (-1) →ₗ[A] Q.down.size.part A (-1))
    (hf0 : T.down.d₀.comp f0 = f1.comp Q.down.d₀) (hf1 : T.down.d₁.comp f1 = f0.comp Q.down.d₁)
    (hg0 : Q.down.d₀.comp g0 = g1.comp T.down.d₀) (hg1 : Q.down.d₁.comp g1 = g0.comp T.down.d₁)
    (h0 : g0.comp f0 = LinearMap.id) (h1 : g1.comp f1 = LinearMap.id) :
    (L).zcomp (zero_add (0:ℤ)) (shapeParityAssembleClosed31 φ g0 g1 hg0 hg1)
      (shapeParityAssembleClosed31 φ f0 f1 hf0 hf1) = ⟨(L).id Q,(L).closed Q⟩ := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  let u := shapeParityAssembleClosed31 φ f0 f1 hf0 hf1
  let v := shapeParityAssembleClosed31 φ g0 g1 hg0 hg1
  change raw φ ((L).m (zero_add (0:ℤ)) v.val u.val) = raw φ ((L).id Q)
  rw [entry_mul,entry_id]
  change shapeParityAssembleMatrix31 T.down.size Q.down.size g0 g1 *
    shapeParityAssembleMatrix31 Q.down.size T.down.size f0 f1 = 1
  rw [shapeParityAssembleMatrix_comp31,h0,h1,shapeParityAssembleMatrix_id31]

theorem shapeParityLiteral_inverseLeft31 (e : ShapeParityFactorEquiv31 Q.down T.down) :
    (L).zcomp (zero_add (0:ℤ)) (shapeParityLiteralBackward31 φ e)
      (shapeParityLiteralForward31 φ e) = ⟨(L).id Q,(L).closed Q⟩ :=
  shapeParityAssembleClosed_zcompId31 φ e.even.toLinearMap e.odd.toLinearMap
    e.even.symm.toLinearMap e.odd.symm.toLinearMap e.d₀ e.d₁ e.inverse_d₀31 e.inverse_d₁31
    (LinearMap.ext e.even.symm_apply_apply) (LinearMap.ext e.odd.symm_apply_apply)

theorem shapeParityLiteral_inverseRight31 (e : ShapeParityFactorEquiv31 Q.down T.down) :
    (L).zcomp (zero_add (0:ℤ)) (shapeParityLiteralForward31 φ e)
      (shapeParityLiteralBackward31 φ e) = ⟨(L).id T,(L).closed T⟩ :=
  shapeParityAssembleClosed_zcompId31 φ e.even.symm.toLinearMap e.odd.symm.toLinearMap
    e.even.toLinearMap e.odd.toLinearMap e.inverse_d₀31 e.inverse_d₁31 e.d₀ e.d₁
    (LinearMap.ext e.even.apply_symm_apply) (LinearMap.ext e.odd.apply_symm_apply)

def shapeParityLiteralMatch31 (e : ShapeParityFactorEquiv31 Q.down T.down) : (L).Match Q T :=
  Table.originalMatchOfClosedProducts31 (L)
    (shapeParityLiteralForward31 φ e) (shapeParityLiteralBackward31 φ e)
    (shapeParityLiteral_inverseLeft31 φ e) (shapeParityLiteral_inverseRight31 φ e)

def shapeParityLiteralHZeroIso31 (e : ShapeParityFactorEquiv31 Q.down T.down) :
    (⟨Q⟩ : Table.OriginalHZeroObj31 (L)) ≅ ⟨T⟩ :=
  Table.originalHZeroMatchIso31 (L) (shapeParityLiteralMatch31 φ e)

theorem shapeParityLiteralHZeroIso_hom31 (e : ShapeParityFactorEquiv31 Q.down T.down) :
    (shapeParityLiteralHZeroIso31 φ e).hom = Table.degreeZero (shapeParityLiteralForward31 φ e) :=
  rfl

#print axioms shapeParityLiteralMatch31
#print axioms shapeParityLiteralHZeroIso_hom31
#print axioms shapeParityLiteral_inverseLeft31
#print axioms shapeParityLiteral_inverseRight31
#print axioms shapeParityLiteralHZeroIso31
end HigherReconstruction.PointRecovery.Morita.Z2
end
