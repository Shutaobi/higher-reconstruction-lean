import HigherReconstruction.DiagonalBRTVActualLiteralRefoldRawArrow31

/-! Compose the two verified-coordinate candidates as exact ordinary
arrows in S.H⁰.  The square compares the original strict x with its
literal Koszul input followed by the actual native Fold. -/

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
variable {Q T : Z2.Label A.normalized.potential}
variable (hQ : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i))
variable (hT : ∀ i, Module.Projective (P k I) ((literalKoszulObj31 T).base.cochain.X i))
set_option maxRecDepth 4900

def literalActualFoldRawComparison31 :
    U.singular.model.dg.Hom (foldOriginalMark31 U (literalKoszulObj31 Q) hQ)
      (U.singular.coh.atModule ((Source.presentation A e).entryCok Q.down)) 0 :=
  U.singular.model.dg.comp (zero_add (0:ℤ))
    (literalRefoldRawArrow31 U hQ) (foldOriginalCokCoordArrow31 U hQ)

include nz

theorem literalActualFoldRawComparison_natural31
    (x : (Z2.literal (algebraMap k (P k I)) A.normalized.potential).dg.ZMap Q T 0) :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (literalActualFoldRawComparison31 U hT)
      (foldOriginalHZero31 U hQ hT (literalKoszulStrictHom31 x)) =
    U.singular.model.dg.comp (zero_add (0:ℤ)) (literalCokerHZero31 U (Table.degreeZero x))
      (literalActualFoldRawComparison31 U hQ) := by
  let D := U.singular.model.dg
  let g := literalKoszulStrictHom31 x
  let a := foldOriginalHZero31 U hQ hT g
  let b := foldOriginalDirectCokArrow31 U hQ hT g
  let c := literalCokerHZero31 U (Table.degreeZero x)
  let i := foldOriginalCokCoordArrow31 U hQ
  let j := foldOriginalCokCoordArrow31 U hT
  let m := literalRefoldRawArrow31 U hQ
  let n := literalRefoldRawArrow31 U hT
  let z : (0:ℤ)+0=0 := zero_add 0
  calc
    _ = D.comp z n (D.comp z j a) := Table.Karoubi.assoc n j a
    _ = D.comp z n (D.comp z b i) :=
      congrArg (D.comp z n) (foldOriginalDirectCok_natural31 U nz hQ hT g)
    _ = D.comp z (D.comp z n b) i := (Table.Karoubi.assoc n b i).symm
    _ = D.comp z (D.comp z c m) i :=
      congrArg (fun v => D.comp z v i) (literalRefoldRawArrow_natural31 U nz hQ hT x)
    _ = _ := Table.Karoubi.assoc c m i

#print axioms literalActualFoldRawComparison31
#print axioms literalActualFoldRawComparison_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
