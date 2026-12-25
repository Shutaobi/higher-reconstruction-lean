import HigherReconstruction.PaperJoins.Sec085LiteralWordRegularColumnCoefficients
import HigherReconstruction.PaperJoins.Sec085ExactWordGradeReadFromHAdjoinBoundary
import HigherReconstruction.PaperJoins.Sec085ActualSYBoothLiteralColumnBoundary

/- Genuine original Ξ. The native, length-one Drinfeld contracting arrow
of the free R-stalk kills the literal projector e on the actual column.
No chosen comparison record and no theorem about the eventual cohomology
are input. Booth's nonpositive comparison is a separate literature step. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85
open PointRecovery.Morita
universe u v w
/-- The differential of a degree-zero sandwich can be computed before
instantiating the very large actual Word Hom complex. -/
private theorem actualCornerContractingArrowDiff85 {k' : Type u} [Field k'] {O : Type w}
    (T : Table.{u,v,w} k' O) (r a : O)
    (j : (T.hom r a).X 0) (p : (T.hom a r).X 0) (s : (T.hom r r).X (-1))
    (hj : (T.hom r a).d 0 j = 0) (hp : (T.hom a r).d 0 p = 0)
    (hs : (T.hom r r).d (-1) s = T.id r) :
    (T.hom a a).d (-1) (T.m (add_zero (-1:ℤ)) (T.m (zero_add (-1:ℤ)) j s) p) =
      T.m (zero_add (0:ℤ)) j p := by
  let u₀ := T.m (zero_add (-1:ℤ)) j s
  have hu : (T.hom r a).d (-1) u₀ = j := by
    change (T.hom r a).d (-1) (T.m (zero_add (-1:ℤ)) j s) = j
    rw [T.leibniz (a:=r) (b:=r) (c:=a) (zero_add (-1:ℤ)) j s,hj,hs]
    simp only [map_zero,LinearMap.zero_apply,zero_add]
    simpa [DiagonalWeights.twist] using (T.unit (a:=r) (b:=a) (p:=0) j).2
  change (T.hom a a).d (-1) (T.m (add_zero (-1:ℤ)) u₀ p) = _
  rw [T.leibniz (a:=a) (b:=r) (c:=a) (add_zero (-1:ℤ)) u₀ p,hu,hp]
  simp [DiagonalWeights.twist]
end HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory PointRecovery.Morita Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open BRTV.BoundedCoh BRTV.BoundedQuotient BRTV.SYStalk.StalkBounded
open BRTV.SYStalk.CWArityRows31 BRTV.SYStalk.OmegaCup31
open HHPrimitive.COS HHBarMap.DGSide FiniteQuotient FiniteQuotient.Standard
open NativeWideHAdjoin85
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
local notation "Λ" => Module.End R (R × M)
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Xq" => actualSYBoothSourceData85 k R M
local notation "ecol" => actualSYBoothColumnEval85 R M
local notation "Acol" => object (actualSYBoothColumnCoh85 R M)
local notation "Kp" => nativePerfectK31 R
local notation "Tw" => nativeWordTable31 k (Kp)
local notation "Yw" => actualWideTableEndTarget85 (Tw) (Acol)

private def literalFreeOut85 : Col →ₗ[R] R :=
  (C R M).p.comp (ecol).toLinearMap

private def literalFreeIn85 : R →ₗ[R] Col :=
  (ecol).symm.toLinearMap.comp (C R M).j

omit [Module.Finite R M] in
private theorem literalFreeFactor85 :
    (literalFreeIn85 R M).comp (literalFreeOut85 R M) =
      ExactImage.regularAction (T:=R) (M:=M) (Xq).e := by
  apply LinearMap.ext
  intro z
  rfl

/-- The boundary is i ε_R p in the literal Word category, not a lift of
a boundary in SY after transport. -/
def actualOriginalLiteralWordRegularBoundary85 :
    {s : (Yw).T // s ∈ (Yw).W (-1) ∧
      (Yw).d s = actualOriginalLiteralWordRegularCoeff85 k R M (Xq).e} := by
  let Q : BRTV.Coh R := { M := R }
  let A₀ := object Q
  have hP : (Kp) A₀ := projectiveCoherentStalk_nativePerfect31 Q
  let eps := epsilonWord31 k (Kp) A₀ hP
  have heps : ((Tw).hom A₀ A₀).d (-1) eps = (Tw).id A₀ :=
    nativeWordTable31_epsilon_d k (Kp) A₀ hP
  let j : (Tw).ZMap A₀ (Acol) 0 := actualLiteralWordOrdinaryCycle85 k (Kp) (N:=Q) (P:=actualSYBoothColumnCoh85 R M)
    (literalFreeIn85 R M)
  let p : (Tw).ZMap (Acol) A₀ 0 := actualLiteralWordOrdinaryCycle85 k (Kp) (N:=actualSYBoothColumnCoh85 R M) (P:=Q)
    (literalFreeOut85 R M)
  have hj : ((Tw).hom A₀ (Acol)).d 0 j.val = 0 := j.property
  have hp : ((Tw).hom (Acol) A₀).d 0 p.val = 0 := p.property
  let u := (Tw).m (zero_add (-1:ℤ)) j.val eps
  let v := (Tw).m (add_zero (-1:ℤ)) u p.val
  have hm : (Tw).m (zero_add (0:ℤ)) j.val p.val =
      (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=actualSYBoothColumnCoh85 R M)
        (P:=actualSYBoothColumnCoh85 R M)
        ((literalFreeIn85 R M).comp (literalFreeOut85 R M))).val :=
    actualLiteralWordOrdinaryComp85 k (Kp) (N:=actualSYBoothColumnCoh85 R M)
      (P:=Q) (Q:=actualSYBoothColumnCoh85 R M) (literalFreeOut85 R M) (literalFreeIn85 R M)
  rw [literalFreeFactor85 k R M] at hm
  have hv : ((Tw).hom (Acol) (Acol)).d (-1) v =
      (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=actualSYBoothColumnCoh85 R M)
        (P:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction (T:=R) (M:=M) (Xq).e)).val :=
    (actualCornerContractingArrowDiff85 (Tw) A₀ (Acol) j.val p.val eps hj hp heps).trans hm
  refine ⟨endPut (Tw) (Acol) (-1) v,⟨v,rfl⟩,?_⟩
  change endD (Tw) (Acol) (endPut (Tw) (Acol) (-1) v) =
    actualOriginalLiteralWordRegularValue85 k R M (Xq).e
  rw [endDPut,hv]
  rfl

/-- This supplies B itself. The map on its degree −1 word is the normalized
corner of the actual i ε_R p; the comparison on H≤0 is not asserted here. -/
def actualOriginalBoothLiteralWordComparison85 :
    NativeLiteralWordBoothComparison85 k R M := by
  let h := actualOriginalLiteralWordRegularBoundary85 k R M
  exact actualLiteralWordComparisonFromGenuineMarkedBoundary85 k R M
    (actualOriginalLiteralWordRegularCoeff85 k R M) (fun _ => rfl)
    (actualOriginalLiteralWordRegularClosed85 k R M) h.val h.property.1 h.property.2

#print axioms actualOriginalLiteralWordRegularBoundary85
#print axioms actualOriginalBoothLiteralWordComparison85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end