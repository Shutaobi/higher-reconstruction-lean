import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyWhisker31

/-! Equality of two actual raw maps in the finite K-homotopy quotient
is precisely one genuine signed K-homotopy. The category's generic
congruence closure adds no further identifications. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

instance nativeKoszulHomotopyCongruence31 : Congruence (nativeKoszulHomotopyRel31 F) where
  equivalence :=
    { refl := nativeKoszulHomotopy_refl31
      symm := nativeKoszulHomotopy_symm31
      trans := nativeKoszulHomotopy_trans31 }
  compLeft := nativeKoszulHomotopy_compLeft31
  compRight := by
    intro X Y Z f f' g h
    exact nativeKoszulHomotopy_compRight31 (F:=F) (A:=X) (B:=Y) (C:=Z) g (f:=f) (g:=f') h

theorem nativeKoszulHomotopy_eq_iff31 {A B : KoszulBounded31 F} (f g : A ⟶ B) :
    (nativeKoszulHomotopyProjection31 F).map f = (nativeKoszulHomotopyProjection31 F).map g ↔
      nativeKoszulHomotopyRel31 F f g :=
  CategoryTheory.Quotient.functor_map_eq_iff (nativeKoszulHomotopyRel31 F) f g

#print axioms nativeKoszulHomotopyCongruence31
#print axioms nativeKoszulHomotopy_eq_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
