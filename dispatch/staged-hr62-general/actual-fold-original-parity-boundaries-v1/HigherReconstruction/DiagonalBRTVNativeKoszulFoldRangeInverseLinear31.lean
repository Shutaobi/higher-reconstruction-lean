import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteInverse31

/-! The two actual finite parity-inverse equations as typed linear
maps.  In the target equation the boundary has the opposite order. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} {f : A ⟶ B}
set_option maxRecDepth 4200

theorem nativeFoldRangeInv_source_linear31 (L : NativeFoldInverse31 f) (p q : ℤ)
    (h : q%2=(p+1)%2) (h' : p%2=(q+1)%2) :
    (foldParityRangeD31 A q p h').comp (nativeFoldRangeSourceH31 L p q h) +
      (nativeFoldRangeSourceH31 L q p h').comp (foldParityRangeD31 A p q h) =
        (nativeFoldRangeInv31 L p).comp (foldParityRangeMap31 f p)-LinearMap.id := by
  apply LinearMap.ext
  intro x
  change
    foldParityRangeD31 A q p h' (nativeFoldRangeSourceH31 L p q h x) +
      nativeFoldRangeSourceH31 L q p h' (foldParityRangeD31 A p q h x) =
        nativeFoldRangeInv31 L p (foldParityRangeMap31 f p x)-x
  exact (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp
    (nativeFoldRangeInv_source31 L p q h h' x)).trans (add_comm _ _))).symm

theorem nativeFoldRangeInv_target_linear31 (L : NativeFoldInverse31 f) (p q : ℤ)
    (h : q%2=(p+1)%2) (h' : p%2=(q+1)%2) :
    (foldParityRangeD31 B q p h').comp (nativeFoldRangeTargetH31 L p q h) +
      (nativeFoldRangeTargetH31 L q p h').comp (foldParityRangeD31 B p q h) =
        LinearMap.id-(foldParityRangeMap31 f p).comp (nativeFoldRangeInv31 L p) := by
  apply LinearMap.ext
  intro x
  change
    foldParityRangeD31 B q p h' (nativeFoldRangeTargetH31 L p q h x) +
      nativeFoldRangeTargetH31 L q p h' (foldParityRangeD31 B p q h x) =
        x-foldParityRangeMap31 f p (nativeFoldRangeInv31 L p x)
  exact eq_sub_iff_add_eq.mpr ((add_right_comm _ _ _).trans
    (nativeFoldRangeInv_target31 L p q h h' x))

#print axioms nativeFoldRangeInv_source_linear31
#print axioms nativeFoldRangeInv_target_linear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
