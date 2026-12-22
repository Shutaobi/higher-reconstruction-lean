import HigherReconstruction.DiagonalBRTVOriginalPrimitiveCokerMarks31

/-! For the actual p₀ primitive and the named residue field, restrict
the original comparison to those very labels. The whole-point mark
uses the *original* cited PV arrow already in Raw; the primitive
coker mark needs no PV assumption. This is an original-model
transport, not a comparison from the native dg Word table. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
local notation "P₀" => normalizedPrimitiveMF31 A
local notation "K₀" => point A.normalized.chart.hb
local notation "Sₚ" => rawOriginalCokerMark31 U P₀
local notation "Sₖ" => U.singular.residue

def rawOriginalPrimitiveResiduePair31 (nz : A.potential ≠ 0) :
    ((free A.normalized.potential).dg.full (fun i : Bool => if i then K₀ else P₀)).Path
      (U.singular.model.dg.full (fun i : Bool => if i then Sₖ else Sₚ)) :=
  (U.comparison.through nz).restrict _ _ (by
    rintro (_ | _)
    · exact rawOriginalCokerCarries31 U nz P₀
    · exact U.comparison.marks nz)

theorem rawOriginalPrimitiveResidue_split31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Split Sₚ Sₖ :=
  ((rawOriginalPrimitiveResiduePair31 U nz).split false true).mp (normalizedPrimitiveMFSplit31 A)

theorem rawOriginalPrimitiveResidue_supported31 (nz : A.potential ≠ 0) :
    U.singular.model.dg.Hull Sₖ Sₚ :=
  .summand (n:=0) (rawOriginalPrimitiveResidue_split31 U nz) .base

theorem rawOriginalPrimitiveCoker_local31 (nz : A.potential ≠ 0) :
    IsLocalRing (H0 (U.singular.model.dg.atLabel Sₚ)) := by
  letI : IsLocalRing (H0 ((free A.normalized.potential).dg.atLabel P₀)) :=
    PointRecovery.Morita.primitive_local A.normalized.blocks A.normalized.chart.hb
      A.normalized.chart.ad A.normalized.normal A.normalized.chart.clean.2
  obtain ⟨v⟩ := (rawOriginalPrimitiveCoker_end31 U nz).viaH0
  exact PointRecovery.Corner.via_local v

/-- In the manuscript's original Z, do not replace K by an unmarked
label: pull the literal primitive coker back along the supplied
original route and use its existing named residue mark. -/
theorem rawOriginalPrimitiveZ_named31 (nz : A.potential ≠ 0) :
    ∃ X : O, L.thickOf K X ∧ U.original.identify.carries X Sₚ ∧
      (Z.world.enhancement.dg.full (fun i : Bool => if i then K else X)).Path
        (U.singular.model.dg.full (fun i : Bool => if i then Sₖ else Sₚ)) := by
  obtain ⟨X,hX⟩ := U.original.identify.total.2 Sₚ
  let p := U.original.identify.restrict (fun i : Bool => if i then K else X)
    (fun i : Bool => if i then Sₖ else Sₚ) (by
      rintro (_ | _)
      · exact hX
      · exact U.original.residue)
  have hS : Z.world.enhancement.dg.Split X K :=
    (p.split false true).mpr (rawOriginalPrimitiveResidue_split31 U nz)
  have hH : Z.world.enhancement.dg.Hull K X := .summand (n:=0) hS .base
  exact ⟨X,(U.cones.hull_iff K X).mp hH,hX,p⟩

#print axioms rawOriginalPrimitiveResiduePair31
#print axioms rawOriginalPrimitiveResidue_split31
#print axioms rawOriginalPrimitiveResidue_supported31
#print axioms rawOriginalPrimitiveCoker_local31
#print axioms rawOriginalPrimitiveZ_named31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
