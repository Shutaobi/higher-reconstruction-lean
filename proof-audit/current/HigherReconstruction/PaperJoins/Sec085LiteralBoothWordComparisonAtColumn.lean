import HigherReconstruction.PaperJoins.Sec085ActualSYBoothLiteralColumnCoefficients
import HigherReconstruction.PaperJoins.Sec085GradedLinearFamilyStrictAssembly
import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumCohomology31

/-! A literal Booth comparison at the right regular column, in the
original native Drinfeld word quotient (not an arbitrary target DGA).
The only published comparison input will be that this actual strict
graded comparison has bijective H in nonpositive degrees. It is
required to have the true coefficient inclusion on ordinary stalks. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre BRTV.BoundedCoh BRTV.BoundedQuotient
open BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded BRTV.SYStalk.CWArityRows31
open DiagonalClasses (cycles cls exacts)
open DiagonalEnriched (boundary_at)
open HHPrimitive.COS HHBarMap.DGSide HHArityCone
open FiniteQuotient FiniteQuotient.Standard
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M]
local notation "Λ" => Module.End R (R × M)
local notation "Col" => FreeComponent.Column R M
local instance : Module.Finite R Col := ExactImage.finiteColumn R M
local notation "Xq" => (actualSYBoothSourceData85 k R M)
local notation "Dfull" => full (actualSYBoothSourceData85 k R M)
local notation "ColObj" => object (actualSYBoothColumnCoh85 R M)
local notation "WordTbl" => nativeWordTable31 k (nativePerfectK31 R)
local notation "WordEnd" => (nativeWordCochain31 k (nativePerfectK31 R) (ColObj) (ColObj))
local notation "SYtbl" => actualSYTable31 k (R:=R)
local notation "Y" => actualSYBoothColumnEnd85 k R M
local notation "CW" => actualCW73FirstDerivedHomInvariant31 k (R:=R)

def nativeBoothLiteralCoefficientPart85 (a : Λ) : (Dfull).W 0 :=
  ⟨(Xq).i a,(Xq).i_mem a⟩

/-- Strict graded form of Booth's component Ξ before transporting
to the chosen SY model. The source is the h-adjoined derived quotient,
and the target is the Drinfeld word end-complex of literal Λe. The
coefficient law is the ordinary zero-length inclusion of the real
left action, not merely an equality of H⁰ classes. -/
structure NativeLiteralWordBoothComparison85 where
  map : ∀ n : ℤ, (Dfull).W n →ₗ[k] (WordEnd).X n
  one : map 0 ⟨1,(Dfull).valid.unit⟩ = (WordTbl).id (ColObj)
  mul : ∀ (p q : ℤ) (x : (Dfull).W p) (y : (Dfull).W q),
    map (p+q) (nativeGradeProduct85 Dfull x y) =
      (WordTbl).m rfl (map p x) (map q y)
  chain : ∀ (p : ℤ) (x : (Dfull).W p),
    (WordEnd).d p (map p x) = map (p+1) (nativeGradeDifferential85 Dfull x)
  coefficient : ∀ a : Λ,
    map 0 (nativeBoothLiteralCoefficientPart85 k R M a) =
      zeroWord k (nativePerfectK31 R) (ordinary (M:=actualSYBoothColumnCoh85 R M)
        (N:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)).val

namespace NativeLiteralWordBoothComparison85
variable {k R M} (B : NativeLiteralWordBoothComparison85 k R M)

def cycle (n : ℤ) : At.cycles (Dfull).W (Dfull).d n →ₗ[k] cycles WordEnd n :=
  ((B.map n).comp (Submodule.inclusion (inf_le_left :
    At.cycles (Dfull).W (Dfull).d n ≤ (Dfull).W n))).codRestrict (cycles WordEnd n) (by
      intro x
      change (WordEnd).d n (B.map n ⟨x.val,x.property.1⟩)=0
      rw [B.chain]
      have e : nativeGradeDifferential85 Dfull (⟨x.val,x.property.1⟩ : (Dfull).W n)=0 :=
        Subtype.ext x.property.2
      rw [e,map_zero])

def onH (n : ℤ) : HHPrimitive.COS.H Dfull n →ₗ[k] DiagonalClasses.H WordEnd n :=
  (At.boundaries (Dfull).W (Dfull).d n).mapQ (exacts WordEnd n) (B.cycle n) (by
    intro z hz
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
    obtain ⟨v,hv,he⟩ := hz
    have hv' : v ∈ (Dfull).W m := by
      rw [show m+1-1=m by omega] at hv
      exact hv
    change (B.cycle (m+1) z).val ∈ DiagonalEnriched.boundaries WordEnd (m+1)
    refine (boundary_at (D:=WordEnd) (n:=m) _).mpr ⟨B.map m ⟨v,hv'⟩,?_⟩
    rw [B.chain]
    exact congrArg (B.map (m+1)) (Subtype.ext he))

theorem onH_cls (n : ℤ) (x : At.cycles (Dfull).W (Dfull).d n) :
    B.onH n ((At.boundaries (Dfull).W (Dfull).d n).mkQ x) =
      cls WordEnd n (B.cycle n x) := rfl

def part (n : ℤ) : (Dfull).W n →ₗ[k] (Y).T :=
  (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) n).comp
    ((actualSYWordEval31 k CW (ColObj) (ColObj) n).comp (B.map n))

def toFamily : NativeGradeFamily85 Dfull Y where
  part := B.part
  grade n x := by
    change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) n
      (actualSYWordEval31 k CW (ColObj) (ColObj) n (B.map n x)) ∈
        actualTableRawSumGrade31 (SYtbl) (ColObj) (ColObj) n
    exact ⟨_,rfl⟩
  one := by
    change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0
      (actualSYWordEval31 k CW (ColObj) (ColObj) 0 (B.map 0 ⟨1,(Dfull).valid.unit⟩)) =
      actualTableRawSumId31 (SYtbl) (ColObj)
    rw [B.one]
    unfold actualTableRawSumId31
    apply congrArg (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0)
    exact (actualSYWordEval_zero31 k CW 0 (idHom (ColObj))).trans
      (actualSYWordTarget_id31 k CW (ColObj))
  mul p q x y := by
    change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (p+q)
      (actualSYWordEval31 k CW (ColObj) (ColObj) (p+q)
        (B.map (p+q) (nativeGradeProduct85 Dfull x y))) =
      actualTableRawSumMul31 (SYtbl)
        (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) p
          (actualSYWordEval31 k CW (ColObj) (ColObj) p (B.map p x)))
        (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) q
          (actualSYWordEval31 k CW (ColObj) (ColObj) q (B.map q y)))
    rw [B.mul]
    let a := actualSYWordEval31 k CW (ColObj) (ColObj) p (B.map p x)
    let b := actualSYWordEval31 k CW (ColObj) (ColObj) q (B.map q y)
    have hm := actualTableRawSumMul_at_to31 (SYtbl)
      (A:=ColObj) (B:=ColObj) (C:=ColObj) (rfl : p+q=p+q) a b
    have hc := actualSYWordEval_mul31 k CW
      (A:=ColObj) (B:=ColObj) (C:=ColObj) (rfl : p+q=p+q) (B.map p x) (B.map q y)
    exact (congrArg (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (p+q)) hc).trans hm.symm
  chain p x := by
    change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (p+1)
      (actualSYWordEval31 k CW (ColObj) (ColObj) (p+1)
        (B.map (p+1) (nativeGradeDifferential85 Dfull x))) =
      actualTableRawSumD31 (SYtbl) (ColObj) (ColObj)
        (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) p
          (actualSYWordEval31 k CW (ColObj) (ColObj) p (B.map p x)))
    rw [← B.chain,actualTableRawSumD_at31]
    exact congrArg (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) (p+1))
      (actualSYWordEval_d31 k CW p (B.map p x)).symm

def transported : StrictDG (Dfull).W (Dfull).d (Y).W (Y).d := B.toFamily.strict

/-- Exact under-Λ comparison: Word ingress is the length-zero
ordinary stalk endomorphism, sent by native CW to actual Θ. -/
theorem transported_onCoeff (a : Λ) :
    B.transported.alg ((Xq).i a) = nativeBoothActualRegularCoeff85 k R M a := by
  have e := B.toFamily.strict_onGrade 0 (nativeBoothLiteralCoefficientPart85 k R M a)
  change B.transported.alg ((Xq).i a) = B.part 0 (nativeBoothLiteralCoefficientPart85 k R M a) at e
  rw [e]
  change actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0
    (actualSYWordEval31 k CW (ColObj) (ColObj) 0
      (B.map 0 (nativeBoothLiteralCoefficientPart85 k R M a))) =
    actualSYRegularRaw85 k R M a
  rw [B.coefficient,actualSYWordEval_zero31]
  unfold actualSYRegularRaw85
  exact congrArg (actualTableRawSumIn31 (SYtbl) (ColObj) (ColObj) 0)
    (actualSYCoherentCycle_val31 k (A:=actualSYBoothColumnCoh85 R M)
      (B:=actualSYBoothColumnCoh85 R M) (ExactImage.regularAction a)).symm

#print axioms NativeLiteralWordBoothComparison85.onH
#print axioms NativeLiteralWordBoothComparison85.transported
#print axioms NativeLiteralWordBoothComparison85.transported_onCoeff
end NativeLiteralWordBoothComparison85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
