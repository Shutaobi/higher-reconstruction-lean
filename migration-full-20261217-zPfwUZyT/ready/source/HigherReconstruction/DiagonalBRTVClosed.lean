import HigherReconstruction.DiagonalBRTVIdempotent
import HigherReconstruction.DiagonalBRTVRetract
import HigherReconstruction.DiagonalBRTVShift
import HigherReconstruction.DiagonalBRTVSummand
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

open Morita
open DiagonalClasses (cls exacts cls_eq)
open DiagonalEnriched (boundary_at)

variable {l : Type w} [Field l] (φ : l →+* R k I)

theorem picture (a b : zeroEnd U) :
    a-b ∈ DiagonalEnriched.boundaries ((Slice.factors p φ).dg.hom U U) 0 ↔ Related a b := by
  have ht := boundary_at (D:=(Slice.factors p φ).dg.hom U U) (n:=-1)
  norm_num at ht
  refine (ht (a-b)).trans ?_
  constructor
  · rintro ⟨t,e⟩; exact ⟨t,e.symm⟩
  · rintro ⟨t,e⟩; exact ⟨t,e.symm⟩

/-- No isolated-critical-point hypothesis. Over the complete formal
local ring, every homotopy idempotent admits a strict representative
and its strict image is a finite graded free factorization. Restricting
the Hom complexes to a field preserves the explicit splitting. -/
theorem closed [Fintype I] {F : R k I} (hF : constantCoeff F = 0) :
    Table.Karoubi.closed (Slice.factors (curvature F) φ).dg := by
  let L := (Slice.factors (curvature F) φ).dg
  intro U e he
  obtain ⟨a,rfl⟩ := (exacts _ _).mkQ_surjective e
  rw [Table.comp_cls,cls_eq] at he
  let x : zeroEnd U := a.val
  obtain ⟨q,hq,idm,rel⟩ := strictRep hF (x:=x) a.property ((picture φ (x*x) x).mp he)
  let C := (basis idm).some
  let V := C.image hq
  let r := C.retract hq
  let i : L.ZMap V U 0 := ⟨r.inn,r.di⟩
  let j : L.ZMap U V 0 := ⟨r.out,r.do'⟩
  refine ⟨V,cls (L.hom V U) 0 i,cls (L.hom U V) 0 j,?_,?_⟩
  · rw [Table.comp_cls]
    exact congrArg (cls (L.hom V V) 0) (Subtype.ext r.back)
  · rw [Table.comp_cls,cls_eq]
    have h : (L.zcomp (zero_add 0) i j).val = q := Subtype.ext (C.realizes hq)
    rw [h]
    exact (picture φ q x).mpr rel

#print axioms picture
#print axioms closed

end HigherReconstruction.PointRecovery.Projector
end
