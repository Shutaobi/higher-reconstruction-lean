import HigherReconstruction.DiagonalBRTVOriginalPrimitiveCokerMarks31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31

/-! A genuine common label family for the primitive cokernel, whole
Fold cokernel, and residue. The native and original target labels are
constructed separately from these same three modules. Both copies of
the selected arrow are literal; this does not define a functor on
arbitrary complexes or identify the copies without a marked comparison. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open Axis.MatrixBar.FirstJet
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)

inductive OriginalPrimitiveStalkLabel31
  | primitive
  | pointCoker
  | residue

def rawPrimitiveStalkCoh31 : OriginalPrimitiveStalkLabel31 → Coh R
  | .primitive => (Source.presentation A e).cokernel (normalizedPrimitiveMF31 A)
  | .pointCoker => (Source.presentation A e).cokernel (point A.normalized.chart.hb)
  | .residue => Coh.residue R

def rawPrimitiveCommonStalk31 (X : OriginalPrimitiveStalkLabel31) : SecondDerived31 R :=
  (qPerf31 R).obj ((qAc R).obj (object (rawPrimitiveStalkCoh31 e X)))

def rawPrimitiveOriginalStalk31 (U : Raw A e Z K) (X : OriginalPrimitiveStalkLabel31) :
    Table.OriginalHZeroObj31 (U.singular.model.dg) :=
  ⟨U.singular.coh.atModule (rawPrimitiveStalkCoh31 e X)⟩

variable {e} (U : Raw A e Z K)

theorem rawPrimitiveOriginalStalk31_primitive :
    rawPrimitiveOriginalStalk31 e U .primitive = rawOriginalPrimitiveHZeroObj31 U := rfl

def rawPrimitiveCommonStalkAug31 (e : R ≃ₐ[k] Hyp A.potential) :
    rawPrimitiveCommonStalk31 e .pointCoker ⟶ rawPrimitiveCommonStalk31 e .residue :=
  (qPerf31 R).map (selectedAc (Source.presentation A e) A.normalized.chart.h A.normalized.chart.hb)

theorem rawPrimitiveCommonStalkAug31_isIso (nz : A.potential ≠ 0) :
    IsIso (rawPrimitiveCommonStalkAug31 e) := by
  let s := Source.presentation A e
  have hC := selectedNativeCone31_perfect_actual k s A.normalized.chart.h A.normalized.chart.hb
    (A.preserves_nonzero nz)
  have hG : (perfectCone31 R) (selectedArrow s A.normalized.chart.h A.normalized.chart.hb) := by
    change nativePerfectK31 R (chainCone31 (selectedArrow s A.normalized.chart.h A.normalized.chart.hb))
    rw [selectedPerfCone31_exact k s A.normalized.chart.h A.normalized.chart.hb]
    exact hC
  exact qPerf31_inverts_native (selectedArrow s A.normalized.chart.h A.normalized.chart.hb) hG

def rawPrimitiveOriginalStalkAug31 :
    rawPrimitiveOriginalStalk31 e U .pointCoker ⟶ rawPrimitiveOriginalStalk31 e U .residue :=
  U.singular.coh.fromMap (M:=rawPrimitiveStalkCoh31 e .pointCoker) (N:=rawPrimitiveStalkCoh31 e .residue)
    ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb)

theorem rawPrimitiveOriginalStalkAug31_isIso (nz : A.potential ≠ 0) :
    IsIso (rawPrimitiveOriginalStalkAug31 U) :=
  (Table.originalHZero_isIso_iff31 U.singular.model.dg
    (U.singular.coh.fromMap (M:=rawPrimitiveStalkCoh31 e .pointCoker) (N:=rawPrimitiveStalkCoh31 e .residue)
      ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb))).mpr
    (U.pv (parameters k I) (A.preserves_nonzero nz) A.normalized.chart.h _ A.normalized.chart.hb)

#print axioms rawPrimitiveOriginalStalk31_primitive
#print axioms rawPrimitiveCommonStalkAug31_isIso
#print axioms rawPrimitiveOriginalStalkAug31_isIso
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
