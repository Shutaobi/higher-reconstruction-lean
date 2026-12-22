import HigherReconstruction.DiagonalBRTVFrozenPrintedSameKMark31
import HigherReconstruction.DiagonalStitchExactHZeroLift31

/-! The prescribed printed primitive's i,p and their two actual residue
composites with the same PV alpha and its inverse, as closed arrows of the
specified original S stitch. Replacing the mark does not assert that an
unrelated Orlov equivalence respects any ordinary arrow. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
open DiagonalClasses (pick)
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev frozenPrintedSameKIncLeft31 :
    U.singular.model.dg.ZMap (frozenPrintedSameKLeft31 U false) (frozenPrintedSameKLeft31 U true) 0 :=
  pick _ 0 (frozenPrintedP0IncS31 U)

abbrev frozenPrintedSameKRetLeft31 :
    U.singular.model.dg.ZMap (frozenPrintedSameKLeft31 U true) (frozenPrintedSameKLeft31 U false) 0 :=
  pick _ 0 (frozenPrintedP0RetS31 U)

abbrev frozenPrintedSameKIncRight31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.ZMap (frozenPrintedSameKRight31 U false) (frozenPrintedSameKRight31 U true) 0 :=
  U.singular.model.dg.zcomp (zero_add (0 : ℤ))
    (rawOriginalLiteralAlphaMatch31 U nz).f (frozenPrintedSameKIncLeft31 U)

abbrev frozenPrintedSameKRetRight31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.ZMap (frozenPrintedSameKRight31 U true) (frozenPrintedSameKRight31 U false) 0 :=
  U.singular.model.dg.zcomp (zero_add (0 : ℤ))
    (frozenPrintedSameKRetLeft31 U) (rawOriginalLiteralAlphaMatch31 U nz).g

theorem frozenPrintedSameKInc_lift31 (nz : A.potential ≠ 0) :
    ∃ z : (frozenPrintedSameKBridge31 U nz).ZMap false true 0,
      ((Table.Stitch.left (frozenPrintedSameKMatch31 U nz)).f false true).app 0 z.val =
        (frozenPrintedSameKIncLeft31 U).val ∧
      ((Table.Stitch.right (frozenPrintedSameKMatch31 U nz)).f false true).app 0 z.val =
        (frozenPrintedSameKIncRight31 U nz).val := by
  let T := U.singular.model.dg
  let m := rawOriginalLiteralAlphaMatch31 U nz
  let x := frozenPrintedSameKIncLeft31 U
  let y := frozenPrintedSameKIncRight31 U nz
  have h : T.comp (zero_add (0 : ℤ)) (Table.degreeZero m.f) (Table.degreeZero x) =
      T.comp (zero_add (0 : ℤ)) (Table.degreeZero y) (T.ident (frozenPrintedSameKLeft31 U false)) :=
    (T.comp_cls (zero_add (0 : ℤ)) m.f x).trans (Table.unitH (Table.degreeZero y)).2.symm
  exact Table.Stitch.exactHZeroLift31 (frozenPrintedSameKMatch31 U nz) x y h

theorem frozenPrintedSameKRet_lift31 (nz : A.potential ≠ 0) :
    ∃ z : (frozenPrintedSameKBridge31 U nz).ZMap true false 0,
      ((Table.Stitch.left (frozenPrintedSameKMatch31 U nz)).f true false).app 0 z.val =
        (frozenPrintedSameKRetLeft31 U).val ∧
      ((Table.Stitch.right (frozenPrintedSameKMatch31 U nz)).f true false).app 0 z.val =
        (frozenPrintedSameKRetRight31 U nz).val := by
  let T := U.singular.model.dg
  let m := rawOriginalLiteralAlphaMatch31 U nz
  let x := frozenPrintedSameKRetLeft31 U
  let y := frozenPrintedSameKRetRight31 U nz
  let e₀ := zero_add (0 : ℤ)
  have h₁ : T.comp e₀ (Table.degreeZero y) (Table.degreeZero m.f) = Table.degreeZero x := by
    calc
      _ = T.comp e₀ (T.comp e₀ (Table.degreeZero x) (Table.degreeZero m.g))
          (Table.degreeZero m.f) :=
        congrArg (fun t => T.comp e₀ t (Table.degreeZero m.f)) (T.comp_cls e₀ x m.g).symm
      _ = T.comp e₀ (Table.degreeZero x) (T.comp e₀ (Table.degreeZero m.g) (Table.degreeZero m.f)) :=
        T.reassocH e₀ e₀ e₀ e₀ _ _ _
      _ = Table.degreeZero x :=
        (congrArg (T.comp e₀ (Table.degreeZero x)) m.gf).trans (Table.unitH (Table.degreeZero x)).2
  have h : T.comp e₀ (T.ident (frozenPrintedSameKLeft31 U false)) (Table.degreeZero x) =
      T.comp e₀ (Table.degreeZero y) (Table.degreeZero m.f) :=
    (Table.unitH (Table.degreeZero x)).1.trans h₁.symm
  exact Table.Stitch.exactHZeroLift31 (frozenPrintedSameKMatch31 U nz) x y h

#print axioms frozenPrintedSameKInc_lift31
#print axioms frozenPrintedSameKRet_lift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
