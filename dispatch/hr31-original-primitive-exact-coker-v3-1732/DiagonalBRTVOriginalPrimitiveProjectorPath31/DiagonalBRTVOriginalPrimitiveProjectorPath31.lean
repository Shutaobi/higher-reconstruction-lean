import HigherReconstruction.DiagonalBRTVOriginalPrimitiveCokerMarks31
import HigherReconstruction.DiagonalBRTVMarkedPathHZero31

/-! Both maps of the original p₀ split are transported on the *same*
two-marked coker path; the image idempotent is not chosen anew on the
original table. No claim about a full native-to-original functor. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K)
local notation "FM" => (free A.normalized.potential)
local notation "P₀" => normalizedPrimitiveMF31 A
local notation "K₀" => point A.normalized.chart.hb
local notation "ρ₀" => A.normalized.blocks.ordinarySplit A.normalized.chart.hb

abbrev normalizedPrimitivePairTable31 (A : Split k I D) : Table.{u,u,0} k Bool :=
  (free A.normalized.potential).dg.full (fun i : Bool =>
    if i then point A.normalized.chart.hb else normalizedPrimitiveMF31 A)

abbrev rawOriginalPrimitivePairTable31 : Table.{u,u,0} k Bool :=
  U.singular.model.dg.full (fun i : Bool => if i then rawOriginalCokerMark31 U K₀
    else rawOriginalCokerMark31 U P₀)

def normalizedPrimitiveIncCycle31 (A : Split k I D) :
    (normalizedPrimitivePairTable31 A).ZMap false true 0 :=
  ⟨(A.normalized.blocks.ordinarySplit A.normalized.chart.hb).inn,
    (A.normalized.blocks.ordinarySplit A.normalized.chart.hb).di⟩

def normalizedPrimitiveRetCycle31 (A : Split k I D) :
    (normalizedPrimitivePairTable31 A).ZMap true false 0 :=
  ⟨(A.normalized.blocks.ordinarySplit A.normalized.chart.hb).out,
    (A.normalized.blocks.ordinarySplit A.normalized.chart.hb).do'⟩

def normalizedPrimitiveProjCycle31 (A : Split k I D) :
    (normalizedPrimitivePairTable31 A).ZMap true true 0 :=
  (normalizedPrimitivePairTable31 A).zcomp (zero_add (0:ℤ))
    (normalizedPrimitiveIncCycle31 A) (normalizedPrimitiveRetCycle31 A)

theorem normalizedPrimitiveProjCycle31_actual (A : Split k I D) :
    (normalizedPrimitiveProjCycle31 A).val.val = A.normalized.blocks.project (fun _ => true) :=
  normalizedPrimitiveActualProj31 A

theorem normalizedPrimitiveIncRet_back31 (A : Split k I D) :
    (normalizedPrimitivePairTable31 A).comp (zero_add (0:ℤ))
      (Table.degreeZero (normalizedPrimitiveRetCycle31 A)) (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) =
      (normalizedPrimitivePairTable31 A).ident false := by
  let T := normalizedPrimitivePairTable31 A
  let i := normalizedPrimitiveIncCycle31 A
  let p := normalizedPrimitiveRetCycle31 A
  have h : T.zcomp (zero_add (0:ℤ)) p i = (⟨T.id false,T.closed false⟩ : T.ZMap false false 0) :=
    Subtype.ext (A.normalized.blocks.ordinarySplit A.normalized.chart.hb).back
  exact (Table.comp_cls (L:=T) (zero_add (0:ℤ)) p i).trans
    (congrArg (fun z : T.ZMap false false 0 => Table.degreeZero z) h)

theorem rawOriginalPrimitiveCokerProjector31 (nz : A.potential ≠ 0) :
    ∃ E : Table.MarkedPathHZero31 (normalizedPrimitivePairTable31 A)
      (rawOriginalPrimitivePairTable31 U),
      (rawOriginalPrimitivePairTable31 U).comp (zero_add (0:ℤ))
        (E.hom true false (Table.degreeZero (normalizedPrimitiveRetCycle31 A)))
        (E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A))) =
          (rawOriginalPrimitivePairTable31 U).ident false ∧
      (rawOriginalPrimitivePairTable31 U).comp (zero_add (0:ℤ))
        (E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A)))
        (E.hom true false (Table.degreeZero (normalizedPrimitiveRetCycle31 A))) =
          E.hom true true (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) := by
  obtain ⟨E⟩ := (rawOriginalPrimitiveCokerPair31 U nz).markedHZero31
  let i := normalizedPrimitiveIncCycle31 A
  let p := normalizedPrimitiveRetCycle31 A
  refine ⟨E, E.map_retract (Table.degreeZero i) (Table.degreeZero p)
    (normalizedPrimitiveIncRet_back31 A), ?_⟩
  exact (E.map_projector (Table.degreeZero i) (Table.degreeZero p)).trans
    (congrArg (E.hom true true)
      (Table.comp_cls (L:=normalizedPrimitivePairTable31 A) (zero_add (0:ℤ)) i p))

#print axioms normalizedPrimitiveProjCycle31_actual
#print axioms normalizedPrimitiveIncRet_back31
#print axioms rawOriginalPrimitiveCokerProjector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
