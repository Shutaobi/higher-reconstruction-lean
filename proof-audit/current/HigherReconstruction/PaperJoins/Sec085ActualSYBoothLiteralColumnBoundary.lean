import HigherReconstruction.PaperJoins.Sec085ActualSYBoothLiteralColumnCoefficients

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory HigherReconstruction.Periodic
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded BRTV.BoundedCoh BRTV.BoundedQuotient
open BRTV.SYStalk.CWArityRows31
open HHPrimitive.COS HHBarMap.DGSide DiagonalWeights
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Λ" => Module.End R (R × M)
local notation "SrcQ" => (actualSYBoothSourceData85 k R M)
local notation "ecol" => (actualSYBoothColumnEval85 R M)
local notation "SYtbl" => actualSYTable31 k (R:=R)
local notation "ColObj" => object (actualSYBoothColumnCoh85 R M)
local notation "Y" => (actualSYBoothColumnEnd85 k R M)
private def actualSYRegularFreeOut85 : Col →ₗ[R] R :=
  (C R M).p.comp (ecol).toLinearMap

private def actualSYRegularFreeIn85 : R →ₗ[R] Col :=
  (ecol).symm.toLinearMap.comp (C R M).j

omit [Module.Finite R M] in
private theorem actualSYRegularFreeFactor85 :
    (actualSYRegularFreeIn85 R M).comp (actualSYRegularFreeOut85 R M) =
      ExactImage.regularAction (T:=R) (M:=M) (SrcQ).e := by
  apply LinearMap.ext
  intro z
  rfl

/-- The exact image of e is a boundary in the *same* native SY end
algebra. R-stalk perfection supplies the actual CW epsilon; the raw
degree -1 homotopy is routed through the actual chosen free summand. -/
theorem nativeBoothActualRegularBoundary85 :
    ∃ s ∈ (Y).W (-1), (Y).d s = nativeBoothActualRegularCoeff85 k R M (SrcQ).e := by
  let Q : BRTV.Coh R := { M := R }
  let A₀ := object Q
  have hP : nativePerfectK31 R A₀ := projectiveCoherentStalk_nativePerfect31 Q
  let hCW := actualCW73FirstDerivedHomInvariant31 k (R:=R)
  let eps := actualSYNativePerfectEpsilon31 k hCW A₀ hP
  have heps : ((SYtbl).hom A₀ A₀).d (-1) eps = (SYtbl).id A₀ :=
    actualSYNativePerfectEpsilon_d31 k hCW A₀ hP
  let j := actualSYCoherentCycle31 k (A:=Q) (B:=actualSYBoothColumnCoh85 R M)
    (actualSYRegularFreeIn85 R M)
  let p := actualSYCoherentCycle31 k (A:=actualSYBoothColumnCoh85 R M) (B:=Q)
    (actualSYRegularFreeOut85 R M)
  have hj : ((SYtbl).hom A₀ (ColObj)).d 0 j.val = 0 := j.property
  have hp : ((SYtbl).hom (ColObj) A₀).d 0 p.val = 0 := p.property
  let u := (SYtbl).m (zero_add (-1:ℤ)) j.val eps
  let v := (SYtbl).m (add_zero (-1:ℤ)) u p.val
  have hu : ((SYtbl).hom A₀ (ColObj)).d (-1) u = j.val := by
    change ((SYtbl).hom A₀ (ColObj)).d (-1) ((SYtbl).m (zero_add (-1:ℤ)) j.val eps) = j.val
    rw [(SYtbl).leibniz (a:=A₀) (b:=A₀) (c:=ColObj) (zero_add (-1:ℤ)) j.val eps,
      hj,heps]
    simp only [map_zero,LinearMap.zero_apply,zero_add]
    have hu₀ := ((SYtbl).unit (a:=A₀) (b:=ColObj) (p:=0) j.val).2
    simpa [DiagonalWeights.twist] using hu₀
  have hv : ((SYtbl).hom (ColObj) (ColObj)).d (-1) v =
      (actualSYCoherentCycle31 k (ExactImage.regularAction (T:=R) (M:=M) (SrcQ).e)).val := by
    change ((SYtbl).hom (ColObj) (ColObj)).d (-1) ((SYtbl).m (add_zero (-1:ℤ)) u p.val) = _
    rw [(SYtbl).leibniz (a:=ColObj) (b:=A₀) (c:=ColObj) (add_zero (-1:ℤ)) u p.val,hu,hp]
    simp only [map_zero]
    have hz : DiagonalWeights.twist (-1:ℤ) (0 : ((SYtbl).hom (ColObj) (ColObj)).X 0) = 0 := by
      simp [DiagonalWeights.twist]
    rw [hz,add_zero]
    have hm : (SYtbl).m (zero_add (0:ℤ)) j.val p.val =
        (actualSYCoherentCycle31 k (A:=actualSYBoothColumnCoh85 R M)
          (B:=actualSYBoothColumnCoh85 R M)
          ((actualSYRegularFreeIn85 R M).comp (actualSYRegularFreeOut85 R M))).val :=
      actualSYCoherentCycle_compRaw85 k R (N:=actualSYBoothColumnCoh85 R M) (P:=Q)
        (Q:=actualSYBoothColumnCoh85 R M) (actualSYRegularFreeOut85 R M) (actualSYRegularFreeIn85 R M)
    rw [actualSYRegularFreeFactor85 k R M] at hm
    exact hm
  refine ⟨actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (-1) v, ⟨v,rfl⟩,?_⟩
  change actualTableRawSumD31 (SYtbl) (ColObj) (ColObj)
      (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (-1) v) = actualSYRegularRaw85 k R M (SrcQ).e
  rw [actualTableRawSumD_at31 (SYtbl),hv]
  rfl

#print axioms nativeBoothActualRegularBoundary85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
