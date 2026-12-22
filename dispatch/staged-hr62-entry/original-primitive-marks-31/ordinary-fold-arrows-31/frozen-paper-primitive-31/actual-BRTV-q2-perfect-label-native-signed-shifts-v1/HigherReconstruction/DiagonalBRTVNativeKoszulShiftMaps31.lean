import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31
import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31

/-! The ordinary native shift really shifts a strict bounded
K(P,F)-module map. It preserves the original K-action and quasi predicate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

private theorem shiftChain_mapCast31 (f : A ⟶ B) {i j : ℤ} (e : i = j)
    (x : A.base.cochain.X i) :
    f.val.app j (castComponent A.base e x) = castComponent B.base e (f.val.app i x) := by
  cases e
  rfl

def nativeKoszulShiftHom31 (f : A ⟶ B) (n : ℤ) : A.nativeKoszulShift31 n ⟶ B.nativeKoszulShift31 n :=
  ⟨nativeShiftChain31 f.val n, by
    intro i x
    let e : target (i+n) (-1) = target i (-1)+n := by simp only [target_eq]; omega
    change f.val.app (target i (-1)+n)
        (degreeSign (P k I) n • castComponent A.base e (A.action.h (i+n) x)) =
      degreeSign (P k I) n • castComponent B.base e (B.action.h (i+n) (f.val.app (i+n) x))
    rw [map_smul,shiftChain_mapCast31,f.property]⟩

theorem nativeKoszulShiftHom_quasi31 (f : A ⟶ B) (n : ℤ) (hf : (quasi31 F) f) :
    (quasi31 F) (nativeKoszulShiftHom31 f n) :=
  nativeShiftChain31_quasi f.val n hf

def nativeKoszulShiftStrictFunctor31 (F : P k I) (n : ℤ) : KoszulBounded31 F ⥤ KoszulBounded31 F where
  obj A := A.nativeKoszulShift31 n
  map f := nativeKoszulShiftHom31 f n
  map_id _ := hom_ext31 fun _ _ => rfl
  map_comp _ _ := hom_ext31 fun _ _ => rfl

#print axioms nativeKoszulShiftHom31
#print axioms nativeKoszulShiftHom_quasi31
#print axioms nativeKoszulShiftStrictFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
