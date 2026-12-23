import HigherReconstruction.D5GeoKernelChart
import HigherReconstruction.JYDisk
import HigherReconstruction.PaperJoins.Sec051ActualMCMOddOnLiteralH0Dual

/-! Compare the actual §5 cutoff to the marked time of THIS D5 algebra.
No equality of cutoffs, identification of Pack records, or new calibration is assumed. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open HHPrimitive COS FiniteQuotient ResidueDual ResidueDual.Series
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open PeifferBar.Adjoined.Modifying.CentreAtMCM
attribute [local instance] Ordered.scalars tower Transfer.disk_finite fibre
  Fibre.MF.scalars local_ring Transfer.noeth complete finiteM
  Series.isLocal Series.isNoetherian Standard.stable_finite cechKModule51
attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars
  MarkedData.ambient MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 230000
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K} (T : MarkedData c)
    (base : Block.RootCondition K) {P : Pack K T.Ordinary} {t : Local.BaseRing c}

/-- In particular P is the actual Standard.target produced by Proposition 5.1.
The only algebra isomorphism passed to the comparison is the identity on T.Ordinary. -/
def originalMarkedDiskOfMCMCoefficient81
    (s : OriginalMCMCoefficientStatement51 K (Local.BaseRing c) T.M P t) :
    Represents T.W (T.markedPack base) := by
  let j := P.chart.intrinsic (T.markedPack base).chart
    (AlgEquiv.refl : T.Ordinary ≃ₐ[K] T.Ordinary)
  exact { e := s.geometric.e.trans j.dual
          left := fun a x => (congrArg j.dual (s.geometric.left a x)).trans
            (j.change.coeff.left a (s.geometric.e x))
          right := fun x a => (congrArg j.dual (s.geometric.right x a)).trans
            (j.change.coeff.right (s.geometric.e x) a) }

/-- Both reductions kill exactly the same classes of the live, unreduced A. -/
theorem originalOwnCutoffKernel81 (P : Pack K T.Ordinary) (a : T.Ordinary) :
    P.chart.q a = 0 ↔ (diskPack c).chart.q (T.diskLabel base a) = 0 := by
  change P.chart.q a = 0 ↔ (T.markedPack base).chart.q a = 0
  exact ⟨fun h => P.chart.descends (T.markedPack base).chart AlgEquiv.refl a h,
    fun h => (T.markedPack base).chart.descends P.chart AlgEquiv.refl a h⟩

/-- It is the image of the original geometric time, not necessarily of the
cutoff selected in §5, that becomes the marked disk parameter. -/
theorem originalOwnCutoffReadsDiskTime81 (P : Pack K T.Ordinary) :
    P.chart.bar (T.markedPack base).chart AlgEquiv.refl
      (P.chart.q (Standard.actual K
        (algebraMap (Local.BaseRing c) (Stable (Local.BaseRing c) T.M) (Local.time c)))) =
      Parameter.parameter K (T.markedPack base).R := by
  let v : Stable (Local.BaseRing c) T.M :=
    algebraMap (Local.BaseRing c) (Stable (Local.BaseRing c) T.M) (Local.time c)
  let β : Stable (Local.BaseRing c) T.M ≃ₐ[K] T.Ordinary := Standard.actual K
  calc
    _ = (T.markedPack base).chart.q (β v) := P.chart.bar_q _ AlgEquiv.refl _
    _ = (diskPack c).chart.q (T.diskLabel base (β v)) := T.quotient_map base _
    _ = (diskPack c).chart.q ((T.chosen base).φ v) :=
      congrArg (fun w => (diskPack c).chart.q ((T.chosen base).φ w)) (β.symm_apply_apply v)
    _ = _ := (T.timeLift base).marked

/-- On every genuine §5 fraction and every class of the original H^-1, the
physical coefficient's value is unchanged after cofinal denominator transport. -/
theorem originalOwnCutoffCechSlot81
    (s : OriginalMCMCoefficientStatement51 K (Local.BaseRing c) T.M P t)
    (z : COS.H T.Q (-1)) (n : ℕ) (a : T.Ordinary) :
    Omega.unwrap ((T.originalMarkedDiskOfMCMCoefficient81 base s).e z)
        ((P.chart.intrinsic (T.markedPack base).chart AlgEquiv.refl).loc
          (Parameter.slot (k:=K) n (P.chart.q a))) =
      originalOddIntoLiteralH0Dual51 s z (CechSupport.Loc.layer t T.Ordinary n a) :=
  ((P.chart.intrinsic (T.markedPack base).chart AlgEquiv.refl).dual_apply
    (s.geometric.e z) (Parameter.slot (k:=K) n (P.chart.q a))).trans
      (originalLiteralH0Dual_mark51 s z n a).symm

#print axioms originalMarkedDiskOfMCMCoefficient81
#print axioms originalOwnCutoffKernel81
#print axioms originalOwnCutoffReadsDiskTime81
#print axioms originalOwnCutoffCechSlot81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
