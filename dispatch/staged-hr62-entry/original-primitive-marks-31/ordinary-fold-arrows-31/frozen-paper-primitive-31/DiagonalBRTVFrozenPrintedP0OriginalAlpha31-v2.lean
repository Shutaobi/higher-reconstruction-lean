import HigherReconstruction.DiagonalBRTVFrozenPrintedP0Coker31
import HigherReconstruction.DiagonalBRTVOriginalLiteralAlphaMatch31

/-! Original ordinary projection on the actual printed p₀ split,
followed by the same established original PV alpha.  This is the
literal ordinary H⁰ calculation; it says nothing about arbitrary
independent marked path transport. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
local notation "C₀" => (rawFrozenPrintedWholeCoh31 e)

abbrev frozenPrintedP0IncS31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule Cₚ) (U.singular.coh.atModule C₀) 0 :=
  U.singular.coh.fromMap (M := Cₚ) (N := C₀) (frozenPrintedP0IncR31 e)

abbrev frozenPrintedP0RetS31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule C₀) (U.singular.coh.atModule Cₚ) 0 :=
  U.singular.coh.fromMap (M := C₀) (N := Cₚ) (frozenPrintedP0RetR31 e)

theorem frozenPrintedP0RetIncS31 :
    U.singular.model.dg.comp (zero_add (0 : ℤ)) (frozenPrintedP0RetS31 U) (frozenPrintedP0IncS31 U) =
      U.singular.model.dg.ident (U.singular.coh.atModule Cₚ) :=
  (U.singular.coh.mul (M := Cₚ) (N := C₀) (T := Cₚ)
      (frozenPrintedP0IncR31 e) (frozenPrintedP0RetR31 e)).symm.trans
    ((congrArg (fun f : (rawFrozenPrintedPartCoh31 e).M →ₗ[R] (rawFrozenPrintedPartCoh31 e).M => U.singular.coh.fromMap (M := Cₚ) (N := Cₚ) f)
      (frozenPrintedP0RetIncR31 e)).trans (U.singular.coh.one Cₚ))

theorem frozenPrintedP0ProjS31 :
    U.singular.model.dg.comp (zero_add (0 : ℤ)) (frozenPrintedP0IncS31 U) (frozenPrintedP0RetS31 U) =
      U.singular.coh.fromMap (M := C₀) (N := C₀) (frozenPrintedP0ProjR31 e) :=
  (U.singular.coh.mul (M := C₀) (N := Cₚ) (T := C₀)
      (frozenPrintedP0RetR31 e) (frozenPrintedP0IncR31 e)).symm.trans
    (congrArg (fun f : (rawFrozenPrintedWholeCoh31 e).M →ₗ[R] (rawFrozenPrintedWholeCoh31 e).M => U.singular.coh.fromMap (M := C₀) (N := C₀) f)
      (frozenPrintedP0ProjR31_comp e).symm)

theorem frozenPrintedP0AlphaClass31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.comp (zero_add (0 : ℤ))
      (Table.degreeZero (rawOriginalLiteralAlphaMatch31 U nz).f) (frozenPrintedP0IncS31 U) =
      U.singular.coh.fromMap (M := Cₚ) (N := Coh.residue R)
        (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (frozenPrintedP0IncR31 e)) := by
  rw [rawOriginalLiteralAlphaMatch31_read U nz]
  exact (U.singular.coh.mul (M := Cₚ) (N := C₀) (T := Coh.residue R)
    (frozenPrintedP0IncR31 e)
    ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb)).symm

#print axioms frozenPrintedP0RetIncS31
#print axioms frozenPrintedP0ProjS31
#print axioms frozenPrintedP0AlphaClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
