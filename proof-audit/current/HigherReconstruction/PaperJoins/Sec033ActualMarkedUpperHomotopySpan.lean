import HigherReconstruction.PaperJoins.Sec033ActualUpperTriangularPeriodDG

/-! The exact original Upper.build/coneSpan comparison of homotopy
equivalent shifted primitive probes is marked over the same u. The
middle actual triangular algebra has the constructed literal period.
The existing strict quasi-isomorphisms are precisely its original
left projection and right projection followed by the signed shift.
Because the degree of u is two, the shift sign fixes u. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Upper
open HigherReconstruction.DiagonalRight HigherReconstruction.DiagonalTower
open HigherReconstruction.DiagonalCurved HigherReconstruction.DiagonalWeights
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalTensor
open HigherReconstruction.DiagonalRect HigherReconstruction.DiagonalEnriched
open HigherReconstruction.FormalDiagonalHessian
open StrictMaps
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
variable {k : Type v} [Field k] (φ : k→+* A)
variable {U V : Probe A p}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem literalUpperBuildLeftPeriod33 (r : ℤ) {f : Ar U (V.shift r) 0}
    {g : Ar (V.shift r) U 0} (e : Inverse f g) :
    (build φ r e).l.f.app 2
      (actualPeriodElement33 (literalTriPeriodicDG33 φ e.df))=
      actualPeriodElement33 (literalProbePeriodicDG33 φ U) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  rfl

theorem literalUpperBuildRightPeriod33 (r : ℤ) {f : Ar U (V.shift r) 0}
    {g : Ar (V.shift r) U 0} (e : Inverse f g) :
    (build φ r e).r.f.app 2
      (actualPeriodElement33 (literalTriPeriodicDG33 φ e.df))=
      actualPeriodElement33 (literalProbePeriodicDG33 φ V) := by
  apply Subtype.ext
  change (shiftOut V r 2 ((actualPeriodElement33 (literalTriPeriodicDG33 φ e.df)).2.1)).val=_
  unfold shiftOut
  rw [LinearMap.comp_apply,sign_eval]
  have h : twist (r*2) ((actualPeriodElement33 (literalTriPeriodicDG33 φ e.df)).2.1)=
      (actualPeriodElement33 (literalTriPeriodicDG33 φ e.df)).2.1 := by
    unfold twist
    rw [if_pos (by omega)]
  rw [h]
  rfl

theorem literalUpperMarkedBuild33 (r : ℤ) {f : Ar U (V.shift r) 0}
    {g : Ar (V.shift r) U 0} (e : Inverse f g) :
    ActualPeriodMarkedZigzag33
      (⟨Endk φ U,literalProbePeriodicDG33 φ U⟩:ActualPeriodMarkedObject33 k)
      (⟨Endk φ V,literalProbePeriodicDG33 φ V⟩:ActualPeriodMarkedObject33 k) :=
  (ActualPeriodMarkedZigzag33.right (actualMarkedArrowOfPeriodElement33 (literalTriPeriodicDG33 φ e.df)
    (literalProbePeriodicDG33 φ U) (build φ r e).l (build φ r e).lq.quasi
    (literalUpperBuildLeftPeriod33 φ r e))).symm.trans
  (.right (actualMarkedArrowOfPeriodElement33 (literalTriPeriodicDG33 φ e.df)
    (literalProbePeriodicDG33 φ V) (build φ r e).r (build φ r e).rq.quasi
    (literalUpperBuildRightPeriod33 φ r e)))

theorem literalUpperMarkedPrimitiveEnd33 {i j : ℤ} (e : i+j=0)
    (x : Ar U V i) (y : Ar V U j)
    (hx : (H U V).d i x=0) (hy : (H V U).d j y=0)
    (yx : pull U.obj V.obj U.obj j i 0 (by omega) x y-idP U∈boundaries (hom U.obj U.obj) 0)
    (xy : pull V.obj U.obj V.obj i j 0 e y x-idP V∈boundaries (hom V.obj V.obj) 0) :
    ActualPeriodMarkedZigzag33
      (⟨Endk φ U,literalProbePeriodicDG33 φ U⟩:ActualPeriodMarkedObject33 k)
      (⟨Endk φ V,literalProbePeriodicDG33 φ V⟩:ActualPeriodMarkedObject33 k) :=
  literalUpperMarkedBuild33 φ i (shifted e x y hx hy yx xy)

#print axioms literalUpperBuildLeftPeriod33
#print axioms literalUpperBuildRightPeriod33
#print axioms literalUpperMarkedBuild33
#print axioms literalUpperMarkedPrimitiveEnd33
end HigherReconstruction.Characteristic.Upper
