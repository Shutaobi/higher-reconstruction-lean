import HigherReconstruction.DiagonalBRTVFibreFoldClosedCokerArrow31
import HigherReconstruction.DiagonalBRTVOriginalPrimitiveProjectorPath31

/-! Literal closed MF i and p yield ordinary R-linear maps on the
actual normalized Fold cokernels. Project these ordinary maps to
the same original S and read the selected augmentation triangle.
The two omitted compatibility equalities concern the *same* marked
Orlov path's H⁰ map, not the construction of the ordinary square. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita Characteristic.Upper
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)

abbrev rawPrimitivePartCoh31 : Coh R :=
  (Source.presentation A e).cokernel (normalizedPrimitiveMF31 A)

abbrev rawPrimitiveWholeCoh31 : Coh R :=
  (Source.presentation A e).cokernel (point A.normalized.chart.hb)

def rawPrimitiveOrdinaryInc31 : (rawPrimitivePartCoh31 e).M →ₗ[R] (rawPrimitiveWholeCoh31 e).M :=
  let r := A.normalized.blocks.ordinarySplit A.normalized.chart.hb
  (Source.presentation A e).foldClosedCokerMap31 r.inn r.di

def rawPrimitiveOrdinaryRet31 : (rawPrimitiveWholeCoh31 e).M →ₗ[R] (rawPrimitivePartCoh31 e).M :=
  let r := A.normalized.blocks.ordinarySplit A.normalized.chart.hb
  (Source.presentation A e).foldClosedCokerMap31 r.out r.do'

def rawPrimitiveOrdinaryProj31 : (rawPrimitiveWholeCoh31 e).M →ₗ[R] (rawPrimitiveWholeCoh31 e).M :=
  let r := A.normalized.blocks.ordinarySplit A.normalized.chart.hb
  (Source.presentation A e).foldClosedCokerMap31 r.proj
    (Piece.closed_product r.inn r.out r.di r.do' (zero_add (0:ℤ)))

omit [IsLocalRing R] in
theorem rawPrimitiveOrdinaryRetInc31 :
    (rawPrimitiveOrdinaryRet31 e).comp (rawPrimitiveOrdinaryInc31 e) =
      (LinearMap.id : (rawPrimitivePartCoh31 e).M →ₗ[R] (rawPrimitivePartCoh31 e).M) :=
  (Source.presentation A e).foldClosedCokerMap31_retract
    (A.normalized.blocks.ordinarySplit A.normalized.chart.hb)

omit [IsLocalRing R] in
theorem rawPrimitiveOrdinaryProj31_comp :
    rawPrimitiveOrdinaryProj31 e = (rawPrimitiveOrdinaryInc31 e).comp (rawPrimitiveOrdinaryRet31 e) :=
  let r := A.normalized.blocks.ordinarySplit A.normalized.chart.hb
  (Source.presentation A e).foldClosedCokerMap31_comp r.inn r.out r.di r.do'

variable {e} (U : Raw A e Z K)
local notation "Cₚ" => rawPrimitivePartCoh31 e
local notation "C₀" => rawPrimitiveWholeCoh31 e

abbrev rawOriginalOrdinaryInc31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule Cₚ) (U.singular.coh.atModule C₀) 0 :=
  U.singular.coh.fromMap (M:=Cₚ) (N:=C₀) (rawPrimitiveOrdinaryInc31 e)

abbrev rawOriginalOrdinaryRet31 :
    U.singular.model.dg.Hom (U.singular.coh.atModule C₀) (U.singular.coh.atModule Cₚ) 0 :=
  U.singular.coh.fromMap (M:=C₀) (N:=Cₚ) (rawPrimitiveOrdinaryRet31 e)

theorem rawOriginalOrdinaryIncRet31_back :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (rawOriginalOrdinaryRet31 U) (rawOriginalOrdinaryInc31 U) =
      U.singular.model.dg.ident (U.singular.coh.atModule Cₚ) :=
  (U.singular.coh.mul (M:=Cₚ) (N:=C₀) (T:=Cₚ) (rawPrimitiveOrdinaryInc31 e) (rawPrimitiveOrdinaryRet31 e)).symm.trans
    ((congrArg (fun f : (rawPrimitivePartCoh31 e).M →ₗ[R] (rawPrimitivePartCoh31 e).M => U.singular.coh.fromMap (M:=Cₚ) (N:=Cₚ) f)
      (rawPrimitiveOrdinaryRetInc31 e)).trans (U.singular.coh.one Cₚ))

theorem rawOriginalOrdinaryProj31 :
    U.singular.model.dg.comp (zero_add (0:ℤ)) (rawOriginalOrdinaryInc31 U) (rawOriginalOrdinaryRet31 U) =
      U.singular.coh.fromMap (M:=C₀) (N:=C₀) (rawPrimitiveOrdinaryProj31 e) :=
  (U.singular.coh.mul (M:=C₀) (N:=Cₚ) (T:=C₀) (rawPrimitiveOrdinaryRet31 e) (rawPrimitiveOrdinaryInc31 e)).symm.trans
    (congrArg (fun f : (rawPrimitiveWholeCoh31 e).M →ₗ[R] (rawPrimitiveWholeCoh31 e).M => U.singular.coh.fromMap (M:=C₀) (N:=C₀) f)
      (rawPrimitiveOrdinaryProj31_comp e).symm)

theorem rawOriginalPrimitiveOrdinaryFSquare31 {N : Coh R} (f : (rawPrimitiveWholeCoh31 e).M →ₗ[R] N.M) :
    U.singular.model.dg.comp (zero_add (0:ℤ))
      (U.singular.coh.fromMap (M:=C₀) (N:=N) f) (rawOriginalOrdinaryInc31 U) =
      U.singular.coh.fromMap (M:=Cₚ) (N:=N) (f.comp (rawPrimitiveOrdinaryInc31 e)) :=
  (U.singular.coh.mul (M:=Cₚ) (N:=C₀) (T:=N) (rawPrimitiveOrdinaryInc31 e) f).symm

theorem rawOriginalPrimitiveOrdinaryAlpha31 :
    U.singular.model.dg.comp (zero_add (0:ℤ))
      (U.singular.coh.fromMap (M:=C₀) (N:=Coh.residue R)
        ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb))
      (rawOriginalOrdinaryInc31 U) =
      U.singular.coh.fromMap (M:=Cₚ) (N:=Coh.residue R)
        (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (rawPrimitiveOrdinaryInc31 e)) :=
  rawOriginalPrimitiveOrdinaryFSquare31 U (N:=Coh.residue R)
    ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb)

/-- Exact finite remaining readback for the same H⁰ interpretation of
the canonical two-labelled Orlov path. An abstract pointed path does
not itself give either of these two literal coker-map identities. -/
structure RawPrimitiveOrdinaryArrowReadback31
    (E : Table.MarkedPathHZero31 (normalizedPrimitivePairTable31 A) (rawOriginalPrimitivePairTable31 U)) : Prop where
  inc : E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) =
    rawOriginalOrdinaryInc31 U
  ret : E.hom true false (Table.degreeZero (normalizedPrimitiveRetCycle31 A)) =
    rawOriginalOrdinaryRet31 U

theorem rawOriginalPrimitiveProjReadback31
    (E : Table.MarkedPathHZero31 (normalizedPrimitivePairTable31 A) (rawOriginalPrimitivePairTable31 U))
    (hE : RawPrimitiveOrdinaryArrowReadback31 U E) :
    E.hom true true (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) =
      U.singular.coh.fromMap (M:=C₀) (N:=C₀) (rawPrimitiveOrdinaryProj31 e) := by
  let i := normalizedPrimitiveIncCycle31 A
  let p := normalizedPrimitiveRetCycle31 A
  have h := E.map_projector (Table.degreeZero i) (Table.degreeZero p)
  have h' := Table.comp_cls (L:=normalizedPrimitivePairTable31 A) (zero_add (0:ℤ)) i p
  refine (congrArg (E.hom true true) h'.symm).trans (h.symm.trans ?_)
  change U.singular.model.dg.comp (zero_add (0:ℤ))
    (E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A)))
    (E.hom true false (Table.degreeZero (normalizedPrimitiveRetCycle31 A))) = _
  rw [hE.inc,hE.ret]
  exact rawOriginalOrdinaryProj31 U

#print axioms rawPrimitiveOrdinaryRetInc31
#print axioms rawPrimitiveOrdinaryProj31_comp
#print axioms rawOriginalOrdinaryIncRet31_back
#print axioms rawOriginalOrdinaryProj31
#print axioms rawOriginalPrimitiveOrdinaryFSquare31
#print axioms rawOriginalPrimitiveOrdinaryAlpha31
#print axioms rawOriginalPrimitiveProjReadback31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
