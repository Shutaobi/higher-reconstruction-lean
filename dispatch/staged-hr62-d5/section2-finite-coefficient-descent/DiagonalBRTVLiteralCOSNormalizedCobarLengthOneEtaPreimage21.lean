import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthOneEtaSupport21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaChain21

/-! The original graded eta has an original graded preimage for every
element of the length-one base. Assemble only the fixed finite support
of the same clean coordinates; no claim of injectivity is made. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobLengthOneEta_preimage21 (st : StrictMinimal (susp J) u m) (i : ℤ)
    (x : normalizedCobIntegralPiece21 k u i) (hx : x.val ∈ normalizedCobLengthAtMost21 k u 1) :
    ∃ y : (zeroCode k (susp J)).X i, (normalizedCobEta21 u st).app i y = x := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let v := E x.val
  let M : (zeroCode k (susp J)).X i →ₗ[k] Words k (CleanBlock21 u) :=
    E.toLinearEquiv.toLinearMap.comp
      ((normalizedCobIntegralPiece21 k u i).subtype.comp (normalizedCobEtaAt21 u st i))
  have hBasis (w : FreeMonoid (CleanBlock21 u)) (hw : w ∈ v.support) :
      MonoidAlgebra.single w (1:k) ∈ LinearMap.range M := by
    obtain ⟨a,ha,he⟩ := normalizedCobLengthOneIntegralSupport_eta21 u st i x hx w hw
    let y : (zeroCode k (susp J)).X i := ⟨Finsupp.single a (1:k),ha⟩
    refine ⟨y,?_⟩
    change E (normalizedCobEtaAt21 u st i y).val = MonoidAlgebra.single w (1:k)
    exact (congrArg E (normalizedCobEtaAt_read21 u st i y)).trans he
  have hwrite : v = Finsupp.linearCombination k (fun w => MonoidAlgebra.single w (1:k)) v := by
    rw [Finsupp.linearCombination_apply]
    calc
      v = Finsupp.sum v Finsupp.single := (Finsupp.sum_single v).symm
      _ = _ := Finsupp.sum_congr fun w _ => by
        rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  have hv : v ∈ LinearMap.range M := by
    rw [hwrite]
    exact BarTriangular.combination_mem (LinearMap.range M) _ v hBasis
  obtain ⟨y,hy⟩ := hv
  refine ⟨y,?_⟩
  apply Subtype.ext
  apply E.injective
  exact hy

#print axioms normalizedCobLengthOneEta_preimage21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
