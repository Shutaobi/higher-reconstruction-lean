import HigherReconstruction.DiagonalBRTVLiteralNativeStandardHull21
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicHull21
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerRep31

/-! Specialization of the published Takahashi order to the standard
matrix-factorization cone convention. Use the standard block cone of
the same published closed arrow, then transport this order to the
representable native Test category. Cokers are the actual `entryCok`
modules, not objects of an unrelated equivalent category.

The geometric order is a named input here: Takahashi Theorems 6.6
and 6.8(1), via the Coker triangle comparison (Bergh–Jorgensen 3.5,
codimension one, and Buchweitz 4.4.1). The native/standard third-object
comparison and all six Test exactness laws are internal. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I}
variable (s : Fibre k R F)
private abbrev literalPublishedStdCutTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalPublishedStdCutTable21 k F

/-- Both operations are on the same original finite matrix labels.
The third object is the signed standard block cone of the actual
closed f. No native triangle or alternate model appears in this input. -/
def literalStandardConeClosure21 (U V : Z2.Label F) : Prop :=
  ∀ Pred : Z2.Label F → Prop,
    (∀ {Q T : Z2.Label F} {n : ℤ}, (ℒ).GrSplit Q T n → Pred T → Pred Q) →
    (∀ {Q T : Z2.Label F} (f : (ℒ).ZMap Q T 0), Pred Q → Pred T →
      Pred (Z2.literalStandardConeOfClosed21 (algebraMap k (P k I)) f)) →
    Pred U → Pred V

def LiteralStandardTakahashiPublished21 : Prop :=
  ∀ U V : Z2.Label F, literalStandardConeClosure21 k U V ↔
    (s.actualLiteralEntryCokerRep31).nf V ⊆ (s.actualLiteralEntryCokerRep31).nf U

omit [Fintype I] [IsLocalRing R] [IsNoetherianRing R] in
theorem actualNativeTestTakahashi_of_standardPublished21
    (h : LiteralStandardTakahashiPublished21 k s) :
    (s.actualLiteralEntryCokerRep31).Takahashi (actualNativeTestPeriodicCat31 (ℒ)) := by
  intro U V
  exact (nativeTestPeriodicHull_iff_thick21 (ℒ) U V).symm.trans
    ((Z2.literalNativeHull_iff_standardCones21 (algebraMap k (P k I)) U V).trans (h U V))

#print axioms literalStandardConeClosure21
#print axioms actualNativeTestTakahashi_of_standardPublished21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
