import HigherReconstruction.PaperJoins.Sec085WideTableEndExactNativeCochains
import HigherReconstruction.PaperJoins.Sec085LiteralBoothWordComparisonAtColumn

/- Recover an actual linear map on every graded native cochain from the
total-algebra evaluation. No equality is inferred from equality on H*. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85
open PointRecovery.Morita
universe u v w
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] {O : Type w}
  (T : Table.{u,v,w} k O) (o : O) (X : HAdjoin.Data k Λ)
variable (E : Evaluation X (actualWideTableEndTarget85 T o))

def actualWideEndEvaluationPart85 (n : ℤ) :
    X.signedPiece n →ₗ[k] (T.hom o o).X n :=
  (LinearEquiv.ofInjective (endPut T o n) (endPutInjective T o n)).symm.toLinearMap.comp
    ((E.alg.toLinearMap.comp (X.signedPiece n).subtype).codRestrict (LinearMap.range (endPut T o n))
      (fun x => E.grade x.property))

theorem actualWideEndEvaluationPartRead85 (n : ℤ) (x : X.signedPiece n) :
    endPut T o n (actualWideEndEvaluationPart85 T o X E n x) = E.alg x.val := by
  let e := LinearEquiv.ofInjective (endPut T o n) (endPutInjective T o n)
  let y : (LinearMap.range (endPut T o n)) := ⟨E.alg x.val,E.grade x.property⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

#print axioms actualWideEndEvaluationPart85
#print axioms actualWideEndEvaluationPartRead85
end HigherReconstruction.PeifferBar.Adjoined.NativeWideHAdjoin85

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open BRTV.BoundedCoh BRTV.BoundedQuotient BRTV.SYStalk.StalkBounded
open HHPrimitive.COS HHBarMap.DGSide
open FiniteQuotient FiniteQuotient.Standard
open NativeWideHAdjoin85
attribute [local instance] NativeWideHAdjoin85.endRing
set_option autoImplicit false
set_option maxRecDepth 10000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
local notation "Λ" => Module.End R (R × M)
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Xq" => actualSYBoothSourceData85 k R M
local notation "DQ" => full (actualSYBoothSourceData85 k R M)
local notation "Acol" => object (actualSYBoothColumnCoh85 R M)
local notation "Tw" => nativeWordTable31 k (nativePerfectK31 R)
local notation "Yw" => actualWideTableEndTarget85 (Tw) (Acol)

/-- Once the closed ordinary action and the single honest free-stalk
boundary are built, all-word strictness and all coefficients of Ξ are
forced by the freely killing algebra and exact read in each grade. -/
def actualLiteralWordComparisonFromGenuineMarkedBoundary85
    (f : Λ →ₐ[k] (Yw).T)
    (hf : ∀ a : Λ, f a = endPut (Tw) (Acol) 0
      (zeroWord k (nativePerfectK31 R) (ordinary (M:=actualSYBoothColumnCoh85 R M)
        (N:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)).val))
    (hclosed : ∀ a : Λ, (Yw).d (f a) = 0)
    (s : (Yw).T) (hs : s ∈ (Yw).W (-1)) (hd : (Yw).d s = f (Xq).e) :
    NativeLiteralWordBoothComparison85 k R M := by
  let hg : ∀ a : Λ, f a ∈ (Yw).W 0 := fun a => ⟨_,(hf a).symm⟩
  let E := NativeWideHAdjoin85.nativeBoothStrictEval85 (Xq) (Yw) f hg hclosed s hs hd
  let part := actualWideEndEvaluationPart85 (Tw) (Acol) (Xq) E
  have hpart (n : ℤ) (x : (DQ).W n) :
      endPut (Tw) (Acol) n (part n x) = E.alg x.val :=
    actualWideEndEvaluationPartRead85 (Tw) (Acol) (Xq) E n x
  refine { map := part, one := ?_, mul := ?_, chain := ?_, coefficient := ?_ }
  · apply endPutInjective (Tw) (Acol) 0
    exact (hpart 0 ⟨1,(DQ).valid.unit⟩).trans E.alg.map_one
  · intro p q x y
    apply endPutInjective (Tw) (Acol) (p+q)
    calc
      _ = E.alg (x.val*y.val) := hpart (p+q) (nativeGradeProduct85 (DQ) x y)
      _ = E.alg x.val * E.alg y.val := E.alg.map_mul x.val y.val
      _ = endPut (Tw) (Acol) p (part p x) * endPut (Tw) (Acol) q (part q y) :=
        congrArg₂ (fun (v w : (Yw).T) => v*w) (hpart p x).symm (hpart q y).symm
      _ = _ := endPutProd (Tw) (Acol) rfl (part p x) (part q y)
  · intro p x
    apply endPutInjective (Tw) (Acol) (p+1)
    calc
      _ = endD (Tw) (Acol) (endPut (Tw) (Acol) p (part p x)) :=
        (endDPut (Tw) (Acol) (part p x)).symm
      _ = endD (Tw) (Acol) (E.alg x.val) := congrArg (endD (Tw) (Acol)) (hpart p x)
      _ = E.alg ((Xq).d x.val) := (E.chain x.val).symm
      _ = _ := (hpart (p+1) (nativeGradeDifferential85 (DQ) x)).symm
  · intro a
    apply endPutInjective (Tw) (Acol) 0
    exact (hpart 0 (nativeBoothLiteralCoefficientPart85 k R M a)).trans
      ((NativeWideHAdjoin85.nativeBoothStrictEval_onCoeff85 (Xq) (Yw) f hg hclosed s hs hd a).trans (hf a))

#print axioms actualLiteralWordComparisonFromGenuineMarkedBoundary85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end