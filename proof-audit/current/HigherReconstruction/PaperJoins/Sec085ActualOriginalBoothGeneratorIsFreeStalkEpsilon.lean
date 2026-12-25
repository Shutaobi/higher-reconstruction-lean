import HigherReconstruction.PaperJoins.Sec085ActualOriginalBoothComparisonInNativeWord

/- The concrete h has no accidental extra normalization: the original
Λe contains R as an actual split summand, so its raw i ε_R p already
obeys e h = h = h e. This is an equality of cochains, not just H. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85
open PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {O : Type w} {T : Table.{u,v,w} k O} {X Z : O}
local infixr:73 " ◈ " => Table.Suffix.Line.mul (L:=T)

theorem actualNativeSplitContractCornerUnchanged85 (i : Table.Suffix.Line.Total T Z X)
    (p : Table.Suffix.Line.Total T X Z) (ε : Table.Suffix.Line.Total T Z Z)
    (hpi : p ◈ i = Table.Suffix.Line.tag (T.id Z)) :
    ((i ◈ p) ◈ ((i ◈ ε) ◈ p)) ◈ (i ◈ p) = (i ◈ ε) ◈ p := by
  have hi : (i ◈ p) ◈ i = i := by
    rw [Table.Suffix.Line.tag_assoc,hpi,Table.Suffix.Line.id_right]
  have hp : p ◈ (i ◈ p) = p := by
    rw [← Table.Suffix.Line.tag_assoc,hpi,Table.Suffix.Line.id_left]
  calc
    _ = (((i ◈ p) ◈ (i ◈ ε)) ◈ p) ◈ (i ◈ p) := by
      rw [Table.Suffix.Line.tag_assoc (i ◈ p) (i ◈ ε) p]
    _ = ((((i ◈ p) ◈ i) ◈ ε) ◈ p) ◈ (i ◈ p) := by
      rw [Table.Suffix.Line.tag_assoc (i ◈ p) i ε]
    _ = ((i ◈ ε) ◈ p) ◈ (i ◈ p) := by rw [hi]
    _ = (i ◈ ε) ◈ p := by
      rw [Table.Suffix.Line.tag_assoc (i ◈ ε) p (i ◈ p),hp]
end HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory PointRecovery.Morita Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open BRTV.BoundedCoh BRTV.BoundedQuotient BRTV.SYStalk.StalkBounded
open BRTV.SYStalk.CWArityRows31 BRTV.SYStalk.OmegaCup31
open HHPrimitive.COS HHBarMap.DGSide FiniteQuotient FiniteQuotient.Standard
open NativeWideHAdjoin85
set_option autoImplicit false
set_option maxRecDepth 12000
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

/-- This is the *original* degree −1 generator, not a degree-zero or
truncated shadow of the killing algebra. -/
def actualOriginalLiteralKillingGenerator85 : (full (Xq)).W (-1) := by
  refine ⟨(Xq).hc,?_⟩
  change (Xq).hc ∈ (Xq).signedPiece (-1)
  rw [(Xq).signed_nonpos (by decide : (-1:ℤ)≤0)]
  exact (Xq).h_mem

/-- Exact cochain coordinate on every genuine strict evaluation, at h.
The only entry of the matrix is the prescribed supported contraction. -/
theorem actualLiteralWordComparisonAtKillingGenerator85
    (f : Λ →ₐ[k] (Yw).T)
    (hf : ∀ a : Λ, f a = endPut (Tw) (Acol) 0
      (zeroWord k (Kp) (ordinary (M:=actualSYBoothColumnCoh85 R M)
        (N:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)).val))
    (hclosed : ∀ a : Λ, (Yw).d (f a) = 0)
    (s : (Yw).T) (hs : s ∈ (Yw).W (-1)) (hd : (Yw).d s = f (Xq).e) :
    endPut (Tw) (Acol) (-1)
      ((actualLiteralWordComparisonFromGenuineMarkedBoundary85 k R M f hf hclosed s hs hd).map
        (-1) (actualOriginalLiteralKillingGenerator85 k R M)) = f (Xq).e * s * f (Xq).e := by
  let hg : ∀ a : Λ, f a ∈ (Yw).W 0 := fun a => ⟨_,(hf a).symm⟩
  let E := NativeWideHAdjoin85.nativeBoothStrictEval85 (Xq) (Yw) f hg hclosed s hs hd
  exact (actualWideEndEvaluationPartRead85 (Tw) (Acol) (Xq) E (-1)
    (actualOriginalLiteralKillingGenerator85 k R M)).trans
      (NativeWideHAdjoin85.nativeBoothStrictEvalH85 (Xq) (Yw) f s)

/-- In the actual column the image of h *is* the very contraction
i ε_R p of the split free summand, before taking cohomology.
There is no arbitrary choice of primitive. -/
theorem actualOriginalBoothKillingGeneratorIsLiteralFreeStalkEpsilon85 :
    endPut (Tw) (Acol) (-1) ((actualOriginalBoothLiteralWordComparison85 k R M).map (-1)
      (actualOriginalLiteralKillingGenerator85 k R M)) =
        (actualOriginalLiteralWordRegularBoundary85 k R M).val := by
  let N := actualSYBoothColumnCoh85 R M
  let L : BRTV.Coh R := { M := R }
  let J : R →ₗ[R] Col := (ecol).symm.toLinearMap.comp (C R M).j
  let P : Col →ₗ[R] R := (C R M).p.comp (ecol).toLinearMap
  let i := (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=L) (P:=N) J).val
  let p := (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=N) (P:=L) P).val
  let ε := epsilonWord31 k (Kp) (object L) (projectiveCoherentStalk_nativePerfect31 L)
  have pJ : P.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (C R M).p ((ecol) ((ecol).symm ((C R M).j x))) = x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have Jp : J.comp P = ExactImage.regularAction (T:=R) (M:=M) (Xq).e := by
    apply LinearMap.ext
    intro x
    rfl
  let I := Table.Suffix.Line.tag (L:=Tw) (X:=object L) (Y:=Acol) i
  let π := Table.Suffix.Line.tag (L:=Tw) (X:=Acol) (Y:=object L) p
  let τ := Table.Suffix.Line.tag (L:=Tw) (X:=object L) (Y:=object L) ε
  have hpi : Table.Suffix.Line.mul (L:=Tw) π I = Table.Suffix.Line.tag ((Tw).id (object L)) := by
    calc
      _ = Table.Suffix.Line.tag ((Tw).m (zero_add (0:ℤ)) p i) := (Table.Suffix.Line.tag_mul _ p i).symm
      _ = _ := by
        have e := actualLiteralWordOrdinaryComp85 k (Kp) (N:=L) (P:=N) (Q:=L) J P
        rw [pJ,actualLiteralWordOrdinaryId85] at e
        exact congrArg (Table.Suffix.Line.tag (L:=Tw)) e
  let f := actualOriginalLiteralWordRegularCoeff85 k R M
  let s := (actualOriginalLiteralWordRegularBoundary85 k R M).val
  have he : f (Xq).e = Table.Suffix.Line.mul (L:=Tw) I π := by
    have e := actualLiteralWordOrdinaryComp85 k (Kp) (N:=N) (P:=L) (Q:=N) P J
    rw [Jp] at e
    exact (congrArg (Table.Suffix.Line.tag (L:=Tw)) e.symm).trans
      (Table.Suffix.Line.tag_mul (zero_add (0:ℤ)) i p)
  have hs : s = Table.Suffix.Line.mul (L:=Tw) (Table.Suffix.Line.mul (L:=Tw) I τ) π := by
    change Table.Suffix.Line.tag ((Tw).m (add_zero (-1:ℤ)) ((Tw).m (zero_add (-1:ℤ)) i ε) p) = _
    rw [Table.Suffix.Line.tag_mul,Table.Suffix.Line.tag_mul]
  have hm := actualLiteralWordComparisonAtKillingGenerator85 k R M f (fun _ => rfl)
    (actualOriginalLiteralWordRegularClosed85 k R M) s
    (actualOriginalLiteralWordRegularBoundary85 k R M).property.1
    (actualOriginalLiteralWordRegularBoundary85 k R M).property.2
  apply hm.trans
  change Table.Suffix.Line.mul (L:=Tw) (Table.Suffix.Line.mul (L:=Tw) (f (Xq).e) s) (f (Xq).e) = s
  rw [he,hs]
  exact actualNativeSplitContractCornerUnchanged85 I π τ hpi

#print axioms actualLiteralWordComparisonAtKillingGenerator85
#print axioms actualOriginalBoothKillingGeneratorIsLiteralFreeStalkEpsilon85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end