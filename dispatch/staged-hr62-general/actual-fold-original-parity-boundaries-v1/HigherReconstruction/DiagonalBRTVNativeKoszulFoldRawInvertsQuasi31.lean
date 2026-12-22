import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawHZero31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldLiteralInverseHZero31

/-! Exact same-model inverse classes for underlying quasi-isomorphisms
between termwise projective strict Koszul objects.  These classes use
the actual two literal Fold primitives, before a localization functor. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31 CategoryTheory
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
variable {Q T : KoszulBounded31 A.normalized.potential}
variable (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))
variable (hT : ∀ i, Module.Projective (P k I) (T.base.cochain.X i))
variable (f : Q ⟶ T) (hf : quasi31 A.normalized.potential f)
set_option maxRecDepth 4800

def foldOriginalHZeroInverse31 :
    U.singular.model.dg.Hom (foldOriginalMark31 U T hT) (foldOriginalMark31 U Q hQ) 0 :=
  literalCokerHZero31 U
    (Table.degreeZero (foldLiteralInverse31 hQ hT (nativeFoldInverse_of_quasi31 f hf hQ hT)))

include nz

theorem foldOriginalHZeroInverse_source31 :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (foldOriginalHZeroInverse31 U hQ hT f hf)
      (foldOriginalHZero31 U hQ hT f) = U.singular.model.dg.ident (foldOriginalMark31 U Q hQ) := by
  let X := nativeFoldInverse_of_quasi31 f hf hQ hT
  let b := Table.degreeZero (foldLiteralInverse31 hQ hT X)
  let a := Table.degreeZero (foldLiteralClosed31 hQ hT f)
  exact (literalCokerHZero_comp31 U nz b a).symm.trans
    ((congrArg (literalCokerHZero31 U) (foldLiteralInverse_sourceClass31 hQ hT X)).trans
      (literalCokerHZero_one31 U nz (foldLiteralLabel31 Q hQ)))

theorem foldOriginalHZeroInverse_target31 :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (foldOriginalHZero31 U hQ hT f)
      (foldOriginalHZeroInverse31 U hQ hT f hf) = U.singular.model.dg.ident (foldOriginalMark31 U T hT) := by
  let X := nativeFoldInverse_of_quasi31 f hf hQ hT
  let b := Table.degreeZero (foldLiteralInverse31 hQ hT X)
  let a := Table.degreeZero (foldLiteralClosed31 hQ hT f)
  exact (literalCokerHZero_comp31 U nz a b).symm.trans
    ((congrArg (literalCokerHZero31 U) (foldLiteralInverse_targetClass31 hQ hT X)).trans
      (literalCokerHZero_one31 U nz (foldLiteralLabel31 T hT)))

#print axioms foldOriginalHZeroInverse31
#print axioms foldOriginalHZeroInverse_source31
#print axioms foldOriginalHZeroInverse_target31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
