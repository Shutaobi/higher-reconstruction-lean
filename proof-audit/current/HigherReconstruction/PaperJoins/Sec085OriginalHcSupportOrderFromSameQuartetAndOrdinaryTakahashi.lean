import HigherReconstruction.PaperJoins.Sec085OriginalSYQuotientStalkWorldFromTwoTriangulatedProperties
import HigherReconstruction.PaperJoins.Sec085OriginalHcBoothOrlovNaturalOnActualEvenArrows
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrdinarySupport51021
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiOrder21
import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.NQDepth

/- The support condition on the original physical singular-Yoneda site is NOT
another abstract classification input. Use the same Coker-normalized
dg equivalence at both modules, transport the actual intrinsic cone/retract
closure, and identify both nonfree loci via actual linear isomorphisms.
The external Takahashi 5.10 ordinary-module statement is the same one the
original pair of endpoints already requires in the separate surface argument. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open ResidueDual.Node.Chart Periodic
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
variable {k I R : Type} [Field k] [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R]
  [IsLocalRing R]

omit [IsLocalRing R] in
private theorem actualNfSubsetOfLinearIso85 (U V : BRTV.Coh R) (e : U.M ≃ₗ[R] V.M) :
    _root_.HigherReconstruction.Periodic.Support.nonfree R U.M ⊆
      _root_.HigherReconstruction.Periodic.Support.nonfree R V.M := by
  rintro p ⟨hp,hu⟩
  refine ⟨hp,?_⟩
  intro hv
  let S := @Ideal.primeCompl R _ p hp
  letI : Module.Free (Localization S) (LocalizedModule S V.M) := hv
  let v : LocalizedModule S U.M ≃ₗ[Localization S] LocalizedModule S V.M :=
    IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S U.M)
      (LocalizedModule.mkLinearMap S V.M) (Localization S) e
  exact hu (Module.Free.of_equiv v.symm)

omit [DecidableEq I] in
theorem actualOriginalSYSupportOrderFromSameQuartet85
    (E : Equation k I R) (a : BRTV.Affine E.F)
    (Q : ConstructedProjectiveQuartetInputs31 (BRTV.Fibre.ofEquiv (F:=E.F) E.coords))
    (d : ℕ) (hc : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d)
    (tak : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) d) :
    Classification E (actualOriginalSYChosenWorld85 k R) (actualOriginalSYStalkGamma85 k R) := by
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  let T := (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let M := (BRTV.ordinary E.F).model.dg
  let q := (Q.orlov31 a).forward a
  have H := actualNativeTestTakahashi_of_standardPublished21 k s
    (literalStandardTakahashi_of_ordinarySupportInverse51021 s a d hc hBase tak)
  intro U V _ _
  let u := (BRTV.ordinary E.F).includeFree.obj U
  let v := (BRTV.ordinary E.F).includeFree.obj V
  let X := (actualSYReferenceSingularity31 k (R:=R)).coh.atModule (s.cokernel U)
  let Z := (actualSYReferenceSingularity31 k (R:=R)).coh.atModule (s.cokernel V)
  have hu : q.carries X u := (Q.orlov31 a).by_entry (Q.entry31 a) a U
  have hv : q.carries Z v := (Q.orlov31 a).by_entry (Q.entry31 a) a V
  have bare : (actualNativeTestPeriodicCat31 T).thickOf X Z ↔
      _root_.HigherReconstruction.Periodic.Support.nonfree R (s.entryCok (Z2.fold V)).M ⊆
      _root_.HigherReconstruction.Periodic.Support.nonfree R (s.entryCok (Z2.fold U)).M :=
    (nativeTestPeriodicHull_iff_thick21 T X Z).symm.trans
      ((q.hull_iff hu hv).trans ((nativeTestPeriodicHull_iff_thick21 M u v).trans (H u v)))
  have hU : _root_.HigherReconstruction.Periodic.Support.nonfree R (s.cokernel U).M =
      _root_.HigherReconstruction.Periodic.Support.nonfree R (s.entryCok (Z2.fold U)).M :=
    Set.Subset.antisymm (actualNfSubsetOfLinearIso85 (s.cokernel U) (s.entryCok (Z2.fold U)) (s.isoCok U))
      (actualNfSubsetOfLinearIso85 (s.entryCok (Z2.fold U)) (s.cokernel U) (s.isoCok U).symm)
  have hV : _root_.HigherReconstruction.Periodic.Support.nonfree R (s.cokernel V).M =
      _root_.HigherReconstruction.Periodic.Support.nonfree R (s.entryCok (Z2.fold V)).M :=
    Set.Subset.antisymm (actualNfSubsetOfLinearIso85 (s.cokernel V) (s.entryCok (Z2.fold V)) (s.isoCok V))
      (actualNfSubsetOfLinearIso85 (s.entryCok (Z2.fold V)) (s.cokernel V) (s.isoCok V).symm)
  change (actualNativeTestPeriodicCat31 T).thickOf X Z ↔
    _root_.HigherReconstruction.Periodic.Support.nonfree R (s.cokernel V).M ⊆
    _root_.HigherReconstruction.Periodic.Support.nonfree R (s.cokernel U).M
  rw [hV,hU]
  exact bare

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models

namespace HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open HigherReconstruction.PointRecovery.Morita HigherReconstruction.Characteristic.K.HExt.Polar
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open BRTV BRTV.Fibre SYStalk.OmegaCup31 BoundedCoh KoszulBounded31 FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
attribute [local instance] First.four
attribute [local instance] Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
variable {k : Type} [Field k] [CharZero k]

/- Synthesize the canonical module over itself at an abstract ring, not
by recursively unfolding the concrete power-series quotient and the
free-MF scalar instances during elaboration of the depth binder. -/
private abbrev canonicalRingModule85 (T : Type) [CommRing T] : Module T T := inferInstance
local instance actualHcRingSelfModule85 (c : k) :
    Module (Local.BaseRing c) (Local.BaseRing c) := canonicalRingModule85 (Local.BaseRing c)

theorem originalHcClassFromOrdinaryTakahashiOnActualSY85 (c : k)
    (depth : Depth.AtLeast (Local.BaseRing c) (Local.BaseRing c) 3)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k (Local.BaseRing c))
    (st : NativeDepthSingletonExtendStacks090R31 (Formal.S k))
    (tak : ActualCohOrdinarySupportInverseTakahashi51021
      (R:=Local.BaseRing c) (Fintype.card Formal.V - 1)) :
    Models.Classification (First.germ c)
      (actualOriginalSYChosenWorld85 k (Local.BaseRing c))
      (actualOriginalSYStalkGamma85 k (Local.BaseRing c)) := by
  let E := First.germ c
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  letI : IsNoetherianRing (Local.BaseRing c) := s.noetherian
  let Q := constructedProjectiveQuartetInputsOfStacks090R31 s (BRTV.affine E.nz)
    (Fintype.card Formal.V - 1) (nonzeroEquationCardPred31 E.sing E.nz) hDr
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 (Local.BaseRing c)) cw st
  have dim : Fintype.card Formal.V - 1 = 3 := by decide
  exact Models.actualOriginalSYSupportOrderFromSameQuartet85 E (BRTV.affine E.nz) Q
    (Fintype.card Formal.V - 1) (nonzeroEquationCardPred31 E.sing E.nz)
    (dim.symm ▸ depth) tak

#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.actualOriginalSYSupportOrderFromSameQuartet85
#print axioms originalHcClassFromOrdinaryTakahashiOnActualSY85
end HigherReconstruction.D5Contact.Formal.Geometry
end