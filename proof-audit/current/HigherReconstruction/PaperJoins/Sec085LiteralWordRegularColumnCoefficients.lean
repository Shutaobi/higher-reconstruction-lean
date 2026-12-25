import HigherReconstruction.PaperJoins.Sec085WideTableEndExactNativeCochains
import HigherReconstruction.PaperJoins.Sec085StrictLiteralWordOrdinaryStalkAction

/- The ordinary coefficient algebra acts in the literal Word end-complex of
the particular original regular column, before passing to Syzygies or H⁰. -/
noncomputable section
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
omit [Module.Finite R M] in
private theorem actualLiteralColumnAction_one85 :
    ExactImage.regularAction (T:=R) (M:=M) (1:Λ) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  change (ecol).symm ((ecol) z) = z
  exact (ecol).symm_apply_apply z

omit [Module.Finite R M] in
private theorem actualLiteralColumnAction_zero85 :
    ExactImage.regularAction (T:=R) (M:=M) (0:Λ) = 0 := by
  apply LinearMap.ext
  intro z
  change (ecol).symm 0 = 0
  exact map_zero _

omit [Module.Finite R M] in
private theorem actualLiteralColumnAction_add85 (a b : Λ) :
    ExactImage.regularAction (a+b) = ExactImage.regularAction a + ExactImage.regularAction b := by
  apply LinearMap.ext
  intro z
  change (ecol).symm (a ((ecol) z) + b ((ecol) z)) =
    (ecol).symm (a ((ecol) z)) + (ecol).symm (b ((ecol) z))
  exact map_add _ _ _

omit [Module.Finite R M] in
private theorem actualLiteralColumnAction_mul85 (a b : Λ) :
    ExactImage.regularAction (a*b) =
      (ExactImage.regularAction a).comp (ExactImage.regularAction b) := by
  apply LinearMap.ext
  intro z
  change (ecol).symm (a (b ((ecol) z))) =
    (ecol).symm (a ((ecol) ((ecol).symm (b ((ecol) z)))))
  rw [LinearEquiv.apply_symm_apply]

omit [Module.Finite R M] in
private theorem actualLiteralColumnAction_algMap85 (r : k) :
    ExactImage.regularAction (T:=R) (M:=M) (algebraMap k Λ r) =
      (algebraMap k R r) • (LinearMap.id : Col →ₗ[R] Col) := by
  rw [IsScalarTower.algebraMap_eq k R Λ]
  apply LinearMap.ext
  intro z
  change (ecol).symm ((algebraMap R Λ (algebraMap k R r)) ((ecol) z)) =
    (algebraMap k R r) • z
  rw [Algebra.algebraMap_eq_smul_one]
  change (ecol).symm ((algebraMap k R r) • ((ecol) z)) = (algebraMap k R r) • z
  rw [map_smul, LinearEquiv.symm_apply_apply]


def actualOriginalLiteralWordRegularValue85 (a : Λ) : (Yw).T :=
  endPut (Tw) (Acol) 0
    (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=actualSYBoothColumnCoh85 R M)
      (P:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)).val

def actualOriginalLiteralWordRegularCoeff85 : Λ →ₐ[k] (Yw).T where
  toFun := actualOriginalLiteralWordRegularValue85 k R M
  map_one' := by
    change actualOriginalLiteralWordRegularValue85 k R M 1 = endPut (Tw) (Acol) 0 ((Tw).id (Acol))
    unfold actualOriginalLiteralWordRegularValue85
    rw [actualLiteralColumnAction_one85 R M,actualLiteralWordOrdinaryId85]
  map_zero' := by
    unfold actualOriginalLiteralWordRegularValue85
    rw [actualLiteralColumnAction_zero85 R M,actualLiteralWordOrdinaryZero85,map_zero]
  map_add' a b := by
    unfold actualOriginalLiteralWordRegularValue85
    rw [actualLiteralColumnAction_add85 R M a b,actualLiteralWordOrdinaryAdd85,map_add]
  map_mul' a b := by
    let N := actualSYBoothColumnCoh85 R M
    let x := (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=N) (P:=N) (ExactImage.regularAction a)).val
    let y := (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=N) (P:=N) (ExactImage.regularAction b)).val
    let hm := endPutProd (Tw) (Acol) (rfl : (0:ℤ)+0=0) x y
    have hc : (Tw).m (rfl : (0:ℤ)+0=0) x y =
        (actualLiteralWordOrdinaryCycle85 k (Kp) (N:=N) (P:=N)
          ((ExactImage.regularAction a).comp (ExactImage.regularAction b))).val :=
      actualLiteralWordOrdinaryComp85 k (Kp) (N:=N) (P:=N) (Q:=N)
        (ExactImage.regularAction b) (ExactImage.regularAction a)
    rw [hc] at hm
    unfold actualOriginalLiteralWordRegularValue85
    rw [actualLiteralColumnAction_mul85 R M]
    exact hm.symm
  commutes' r := by
    unfold actualOriginalLiteralWordRegularValue85
    rw [actualLiteralColumnAction_algMap85 k R M r,actualLiteralWordOrdinaryScalar85,
      map_smul,actualLiteralWordOrdinaryId85,Algebra.algebraMap_eq_smul_one]
    rfl

theorem actualOriginalLiteralWordRegularClosed85 (a : Λ) :
    (Yw).d (actualOriginalLiteralWordRegularCoeff85 k R M a) = 0 := by
  let c := actualLiteralWordOrdinaryCycle85 k (Kp) (N:=actualSYBoothColumnCoh85 R M)
    (P:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)
  change endD (Tw) (Acol) (endPut (Tw) (Acol) 0 c.val) = 0
  rw [endDPut,c.property,map_zero]

#print axioms actualOriginalLiteralWordRegularCoeff85
#print axioms actualOriginalLiteralWordRegularClosed85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end