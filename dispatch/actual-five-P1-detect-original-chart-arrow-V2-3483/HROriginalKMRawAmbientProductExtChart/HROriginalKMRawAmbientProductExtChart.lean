import HROriginalKMRawAmbientAffineProduct
import HROriginalKMRawAmbientFiveRange

/-! Relative product extensionality on the original ambient, whenever
one map is known to land in a given raw affine chart. Exact five-factor
inverse ranges force the other map into the same chart, and actual
all-scheme affine product extensionality then applies. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalKMMarkedAffineProduct HROriginalRawAmbientFiveFlip
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawAmbientGlue
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}}

attribute [local instance] lineInclude_isOpen
attribute [local instance] literalOriginalRawAmbientIncl_open

theorem rawAmbientProductAffineFactorReads (a : RawOriginalProjectiveFrame)
    (m : X ⟶ rawAmbientAffineSpec K) (j : P1Slot) :
    ((m ≫ (rawAmbientAffineProductIso K).hom) ≫ markedAffineFactor (HROriginalWireBase.Raw K) P1Slot j) ≫
        lineInclude (HROriginalWireBase.Raw K) (frameMarks a j) =
      (m ≫ literalOriginalRawAmbientIncl K a) ≫ rawAmbientToLine K j := by
  simp only [Category.assoc, rawAmbientAffineProductIso_toFactor, rawAmbientToLine_on_chart, rawChartToLine]

theorem rawAmbientProductAffineBaseReads (a : RawOriginalProjectiveFrame)
    (m : X ⟶ rawAmbientAffineSpec K) :
    (m ≫ (rawAmbientAffineProductIso K).hom) ≫ markedAffineToBase (HROriginalWireBase.Raw K) P1Slot =
      (m ≫ literalOriginalRawAmbientIncl K a) ≫ originalRawAmbientToPolynomial K := by
  simp only [Category.assoc, rawAmbientAffineProductIso_toBase]
  apply congrArg (fun h => m ≫ h)
  exact (originalRawAmbientToPolynomial_reads K ⟨a.firstV,a.residual⟩).symm

theorem rawAmbientProduct_ext_on_chart (a : RawOriginalProjectiveFrame) (m n : X ⟶ literalOriginalRawAmbient K)
    (hm : Set.range m.base ⊆ Set.range (literalOriginalRawAmbientIncl K a).base)
    (h : ∀ j : P1Slot, m ≫ rawAmbientToLine K j = n ≫ rawAmbientToLine K j) : m = n := by
  let j := literalOriginalRawAmbientIncl K a
  have hn : Set.range n.base ⊆ Set.range j.base := by
    rintro _ ⟨x, rfl⟩
    apply (rawAmbientToLine_productChart_exactRange K a (n.base x)).mpr
    intro d
    have hx := (rawAmbientToLine_productChart_exactRange K a (m.base x)).mp (hm ⟨x, rfl⟩) d
    have he := congrArg (fun f : X ⟶ markedP1 (HROriginalWireBase.Raw K) => f.base x) (h d)
    change (m ≫ rawAmbientToLine K d).base x = (n ≫ rawAmbientToLine K d).base x at he
    rw [Scheme.comp_base_apply, Scheme.comp_base_apply] at he
    rwa [← he]
  let M := IsOpenImmersion.lift j m hm
  let N := IsOpenImmersion.lift j n hn
  have hM : M ≫ j = m := IsOpenImmersion.lift_fac _ _ _
  have hN : N ≫ j = n := IsOpenImmersion.lift_fac _ _ _
  have hbase : m ≫ originalRawAmbientToPolynomial K = n ≫ originalRawAmbientToPolynomial K := by
    rw [← rawAmbientToLine_over_polynomial K none, ← Category.assoc, ← Category.assoc, h none]
  have hMN : M ≫ (rawAmbientAffineProductIso K).hom = N ≫ (rawAmbientAffineProductIso K).hom := by
    apply markedAffine_hom_ext
    · rw [rawAmbientProductAffineBaseReads, rawAmbientProductAffineBaseReads, hM, hN]
      exact hbase
    · intro d
      apply (cancel_mono (lineInclude (HROriginalWireBase.Raw K) (frameMarks a d))).mp
      rw [rawAmbientProductAffineFactorReads, rawAmbientProductAffineFactorReads, hM, hN]
      exact h d
  have hMN' : M = N := (cancel_mono (rawAmbientAffineProductIso K).hom).mp hMN
  rw [← hM, ← hN, hMN']

#print axioms rawAmbientProductAffineFactorReads
#print axioms rawAmbientProductAffineBaseReads
#print axioms rawAmbientProduct_ext_on_chart

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
