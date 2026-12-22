import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralInverseBoundary31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31

/-! The inverse of the identical folded arrow in actual literal H⁰. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open DiagonalClasses (cls_eq)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B : KoszulBounded31 F} {f : A ⟶ B}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
variable (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
set_option maxRecDepth 4800

private abbrev foldLiteralInverseTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "D₀" => foldLiteralInverseTable31 F

theorem foldLiteralInverse_sourceClass31 (L : NativeFoldInverse31 f) :
    (D₀).comp (zero_add (0:ℤ)) (Table.degreeZero (foldLiteralInverse31 hA hB L))
      (Table.degreeZero (foldLiteralClosed31 hA hB f)) = (D₀).ident (foldLiteralLabel31 A hA) := by
  let Q := foldLiteralLabel31 A hA
  let a := foldLiteralClosed31 hA hB f
  let b := foldLiteralInverse31 hA hB L
  let ab : (D₀).ZMap Q Q 0 := (D₀).zcomp (zero_add (0:ℤ)) b a
  let j := Z2.literalClosedOne31 (algebraMap k (P k I)) Q
  have hh : Table.degreeZero ab = Table.degreeZero j :=
    (cls_eq ab j).mpr ((boundary_at (D:=(D₀).hom Q Q) (n:=(-1:ℤ)) (ab.val-j.val)).mpr
      ⟨foldLiteralSourceHomotopy31 hA L,foldLiteralSourceHomotopy_d31 hA hB L⟩)
  exact ((D₀).comp_cls (zero_add (0:ℤ)) b a).trans hh

theorem foldLiteralInverse_targetClass31 (L : NativeFoldInverse31 f) :
    (D₀).comp (zero_add (0:ℤ)) (Table.degreeZero (foldLiteralClosed31 hA hB f))
      (Table.degreeZero (foldLiteralInverse31 hA hB L)) = (D₀).ident (foldLiteralLabel31 B hB) := by
  let Q := foldLiteralLabel31 B hB
  let a := foldLiteralClosed31 hA hB f
  let b := foldLiteralInverse31 hA hB L
  let ba : (D₀).ZMap Q Q 0 := (D₀).zcomp (zero_add (0:ℤ)) a b
  let j := Z2.literalClosedOne31 (algebraMap k (P k I)) Q
  have hh : Table.degreeZero j = Table.degreeZero ba :=
    (cls_eq j ba).mpr ((boundary_at (D:=(D₀).hom Q Q) (n:=(-1:ℤ)) (j.val-ba.val)).mpr
      ⟨foldLiteralTargetHomotopy31 hB L,foldLiteralTargetHomotopy_d31 hA hB L⟩)
  exact ((D₀).comp_cls (zero_add (0:ℤ)) a b).trans hh.symm

#print axioms foldLiteralInverse_sourceClass31
#print axioms foldLiteralInverse_targetClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
