import HigherReconstruction.DiagonalBRTVOriginalOrlovSameRouteEta31
import HigherReconstruction.DiagonalBRTVOriginalPrimitiveOrdinarySquares31

/-! The minimal two-arrow fragment of canonical Orlov normalization
needed to read the primitive projector. One fixed pair of entry
components serves both inclusion and retraction; then p₀ and its
triangle with the literal augmentation follow, without a third readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
local notation "s" => Source.presentation A e
local notation "𝒟" => (free A.normalized.potential).dg
local notation "ℳ" => (ordinary A.normalized.potential).model.dg
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalOrlovPrimitiveMFLabel31 (A : Split k I J) (a : Bool) :
    (free A.normalized.potential).Obj :=
  if a then point A.normalized.chart.hb else normalizedPrimitiveMF31 A

abbrev originalOrlovPrimitiveH0Label31 (A : Split k I J) (a : Bool) :
    Table.OriginalHZeroObj31 (free A.normalized.potential).dg := ⟨originalOrlovPrimitiveMFLabel31 A a⟩

abbrev originalOrlovPrimitiveEntryLabel31 (A : Split k I J) (a : Bool) :
    Z2.Label A.normalized.potential := ULift.up (Z2.fold (originalOrlovPrimitiveMFLabel31 A a))

abbrev originalOrlovPrimitiveFoldObj31 (a : Bool) :
    Table.OriginalHZeroObj31 U.singular.model.dg :=
  Fibre.originalFoldCokerObj31 U.singular s (originalOrlovPrimitiveMFLabel31 A a)

abbrev originalOrlovPrimitiveMap31 {a b : Bool} (f : (normalizedPrimitivePairTable31 A).Hom a b 0) :
    (originalOrlovOnFoldH031 U nz).obj (originalOrlovPrimitiveH0Label31 A a) ⟶
      (originalOrlovOnFoldH031 U nz).obj (originalOrlovPrimitiveH0Label31 A b) :=
  (originalOrlovOnFoldH031 U nz).map
    (show originalOrlovPrimitiveH0Label31 A a ⟶ originalOrlovPrimitiveH0Label31 A b from f)

abbrev originalOrlovPrimitiveEntryMap31 {a b : Bool}
    (f : (normalizedPrimitivePairTable31 A).ZMap a b 0) :
    originalOrlovEntryCohObj31 U (originalOrlovPrimitiveEntryLabel31 A a) ⟶
      originalOrlovEntryCohObj31 U (originalOrlovPrimitiveEntryLabel31 A b) :=
  Fibre.originalEntryCokerArrow31 U.singular s f.val f.property

/-- Just the two actual morphisms. The components must be shared
between the comparisons and belong to the actual inverse of the
chosen Orlov route, not to another coker comparison. -/
structure OriginalOrlovPrimitiveEntryNormalization31 where
  η (a : Bool) : (originalOrlovLiteralInverseH031 U nz).obj ⟨originalOrlovPrimitiveEntryLabel31 A a⟩ ≅
      originalOrlovEntryCohObj31 U (originalOrlovPrimitiveEntryLabel31 A a)
  inc : originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) ≫ (η true).hom =
    (η false).hom ≫ originalOrlovPrimitiveEntryMap31 U (normalizedPrimitiveIncCycle31 A)
  ret : originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveRetCycle31 A)) ≫ (η false).hom =
    (η true).hom ≫ originalOrlovPrimitiveEntryMap31 U (normalizedPrimitiveRetCycle31 A)

def originalOrlovPrimitiveNorm_of_entry31 (N : OriginalOrlovEntryNormalization31 U nz) :
    OriginalOrlovPrimitiveEntryNormalization31 U nz where
  η a := N.η (originalOrlovPrimitiveEntryLabel31 A a)
  inc := N.on_cycle (Fibre.foldEntryClosed31 (normalizedPrimitiveIncCycle31 A).val
    (normalizedPrimitiveIncCycle31 A).property)
  ret := N.on_cycle (Fibre.foldEntryClosed31 (normalizedPrimitiveRetCycle31 A).val
    (normalizedPrimitiveRetCycle31 A).property)

abbrev originalOrlovPrimitiveFoldEta31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) (a : Bool) :
    (originalOrlovOnFoldH031 U nz).obj (originalOrlovPrimitiveH0Label31 A a) ≅
      originalOrlovPrimitiveFoldObj31 U a :=
  (N.η a).trans (Fibre.originalFoldEntryIso31 U.singular s (originalOrlovPrimitiveMFLabel31 A a)).symm

theorem originalOrlovPrimitiveFoldInc31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) ≫
      (originalOrlovPrimitiveFoldEta31 U nz N true).hom =
      (originalOrlovPrimitiveFoldEta31 U nz N false).hom ≫
        (show originalOrlovPrimitiveFoldObj31 U false ⟶ originalOrlovPrimitiveFoldObj31 U true from
          rawOriginalOrdinaryInc31 U) :=
  Fibre.originalFold_eta_from_entry31 U.singular s
    (normalizedPrimitiveIncCycle31 A).val (normalizedPrimitiveIncCycle31 A).property
    (N.η false) (N.η true)
    (originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveIncCycle31 A))) N.inc

theorem originalOrlovPrimitiveFoldRet31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveRetCycle31 A)) ≫
      (originalOrlovPrimitiveFoldEta31 U nz N false).hom =
      (originalOrlovPrimitiveFoldEta31 U nz N true).hom ≫
        (show originalOrlovPrimitiveFoldObj31 U true ⟶ originalOrlovPrimitiveFoldObj31 U false from
          rawOriginalOrdinaryRet31 U) :=
  Fibre.originalFold_eta_from_entry31 U.singular s
    (normalizedPrimitiveRetCycle31 A).val (normalizedPrimitiveRetCycle31 A).property
    (N.η true) (N.η false)
    (originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveRetCycle31 A))) N.ret

theorem originalOrlovPrimitiveFoldProjector31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) ≫
      (originalOrlovPrimitiveFoldEta31 U nz N true).hom =
      (originalOrlovPrimitiveFoldEta31 U nz N true).hom ≫
        (show originalOrlovPrimitiveFoldObj31 U true ⟶ originalOrlovPrimitiveFoldObj31 U true from
          U.singular.coh.fromMap (M:=rawPrimitiveWholeCoh31 e) (N:=rawPrimitiveWholeCoh31 e)
            (rawPrimitiveOrdinaryProj31 e)) := by
  let T := normalizedPrimitivePairTable31 A
  let a : originalOrlovPrimitiveH0Label31 A false ⟶ originalOrlovPrimitiveH0Label31 A true :=
    Table.degreeZero (normalizedPrimitiveIncCycle31 A)
  let b : originalOrlovPrimitiveH0Label31 A true ⟶ originalOrlovPrimitiveH0Label31 A false :=
    Table.degreeZero (normalizedPrimitiveRetCycle31 A)
  let G := originalOrlovOnFoldH031 U nz
  have hproj : b ≫ a =
      (show originalOrlovPrimitiveH0Label31 A true ⟶ originalOrlovPrimitiveH0Label31 A true from
        Table.degreeZero (normalizedPrimitiveProjCycle31 A)) :=
    Table.comp_cls (L:=T) (zero_add (0:ℤ)) (normalizedPrimitiveIncCycle31 A)
      (normalizedPrimitiveRetCycle31 A)
  have hG : originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) =
      G.map b ≫ G.map a :=
    (congrArg (G.map (X:=originalOrlovPrimitiveH0Label31 A true) (Y:=originalOrlovPrimitiveH0Label31 A true))
      hproj.symm).trans (G.map_comp b a)
  let e₀ := (originalOrlovPrimitiveFoldEta31 U nz N true).hom
  let eₚ := (originalOrlovPrimitiveFoldEta31 U nz N false).hom
  let i : originalOrlovPrimitiveFoldObj31 U false ⟶ originalOrlovPrimitiveFoldObj31 U true :=
    rawOriginalOrdinaryInc31 U
  let p : originalOrlovPrimitiveFoldObj31 U true ⟶ originalOrlovPrimitiveFoldObj31 U false :=
    rawOriginalOrdinaryRet31 U
  have hi : G.map a ≫ e₀ = eₚ ≫ i := originalOrlovPrimitiveFoldInc31 U nz N
  have hp : G.map b ≫ eₚ = e₀ ≫ p := originalOrlovPrimitiveFoldRet31 U nz N
  rw [hG]
  calc
    (G.map b ≫ G.map a) ≫ e₀ = G.map b ≫ (G.map a ≫ e₀) := Category.assoc _ _ _
    _ = G.map b ≫ (eₚ ≫ i) := congrArg (fun g => G.map b ≫ g) hi
    _ = (e₀ ≫ p) ≫ i := (Category.assoc _ _ _).symm.trans
      (congrArg (fun g => g ≫ i) hp)
    _ = e₀ ≫ (p ≫ i) := Category.assoc _ _ _
    _ = _ := congrArg (fun g => e₀ ≫ g) (rawOriginalOrdinaryProj31 U)

abbrev originalOrlovPrimitiveAlpha31 : originalOrlovPrimitiveFoldObj31 U true ⟶
    (⟨U.singular.coh.atModule (Coh.residue R)⟩ : Table.OriginalHZeroObj31 U.singular.model.dg) :=
  U.singular.coh.fromMap (M:=rawPrimitiveWholeCoh31 e) (N:=Coh.residue R)
    (s.comparison A.normalized.chart.h A.normalized.chart.hb)

theorem originalOrlovPrimitiveAlphaTriangle31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    (originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) ≫
      (originalOrlovPrimitiveFoldEta31 U nz N true).hom) ≫ originalOrlovPrimitiveAlpha31 U =
        (originalOrlovPrimitiveFoldEta31 U nz N false).hom ≫
          (show originalOrlovPrimitiveFoldObj31 U false ⟶
            (⟨U.singular.coh.atModule (Coh.residue R)⟩ : Table.OriginalHZeroObj31 U.singular.model.dg) from
              U.singular.coh.fromMap (M:=rawPrimitivePartCoh31 e) (N:=Coh.residue R)
                ((s.comparison A.normalized.chart.h A.normalized.chart.hb).comp (rawPrimitiveOrdinaryInc31 e))) := by
  rw [originalOrlovPrimitiveFoldInc31 U nz N,Category.assoc]
  exact congrArg (fun g => (originalOrlovPrimitiveFoldEta31 U nz N false).hom ≫ g)
    (rawOriginalPrimitiveOrdinaryAlpha31 U)

#print axioms originalOrlovPrimitiveNorm_of_entry31
#print axioms originalOrlovPrimitiveFoldInc31
#print axioms originalOrlovPrimitiveFoldRet31
#print axioms originalOrlovPrimitiveFoldProjector31
#print axioms originalOrlovPrimitiveAlphaTriangle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
