import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEval21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordGrade21

/-! The existing native block evaluation maps each original integer
piece into the same degree tag of the actual target corner. Only the
ordinary finite-support algebra and its grading are used here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

private theorem nativeBlockEval_cleanWord_range21 (xs : List (CleanBlock21 (⟨0,j⟩ : Sigma J))) :
    nativeBlockEval21 Z j T (normalizedCobCleanWord21 k (⟨0,j⟩ : Sigma J) xs) ∈
      LinearMap.range (cornerTag21 Y (degree normalizedCobCleanBlockDegree21 xs)) := by
  let u : Sigma J := ⟨0,j⟩
  let E := nativeBlockEval21 Z j T
  induction xs with
  | nil =>
    refine ⟨Y.u,?_⟩
    change cornerTag21 Y 0 Y.u = E 1
    exact (cornerTag_unit21 Y).trans (map_one E).symm
  | cons b ys ih =>
    obtain ⟨y,hy⟩ := ih
    let p := normalizedCobCleanBlockDegree21 b
    let q := degree normalizedCobCleanBlockDegree21 ys
    let n := degree normalizedCobCleanBlockDegree21 (b::ys)
    let x : Y.c.X p := blockValue21 Z T b.val.val
    have e : p+q = n := rfl
    have hx : cornerTag21 Y p x = E (normalizedBlock21 (k:=k) u b.val) :=
      (nativeBlockEval_onBlock21 Z j T b.val).symm
    refine ⟨Y.m e x y,?_⟩
    calc
      cornerTag21 Y n (Y.m e x y) = cornerTag21 Y p x * cornerTag21 Y q y :=
        (cornerTag_mul21 Y e x y).symm
      _ = E (normalizedBlock21 (k:=k) u b.val) * E (normalizedCobCleanWord21 k u ys) :=
        congrArg₂ (fun a b : CornerTotal21 Y => a*b) hx hy
      _ = _ := (map_mul E _ _).symm

theorem nativeBlockEval_integral_range21 (n : ℤ)
    (x : normalizedCobIntegralPiece21 k (⟨0,j⟩ : Sigma J) n) :
    nativeBlockEval21 Z j T x.val ∈ LinearMap.range (cornerTag21 Y n) := by
  let u : Sigma J := ⟨0,j⟩
  let E := normalizedCobCleanWordCoordinates21 k u
  let e := nativeBlockEval21 Z j T
  let P : FreeMonoid (CleanBlock21 u) → CornerTotal21 Y := fun w =>
    e (normalizedCobCleanWord21 k u (FreeMonoid.toList w))
  let L : Words k (CleanBlock21 u) →ₗ[k] CornerTotal21 Y :=
    e.toLinearMap.comp E.symm.toLinearEquiv.toLinearMap
  have hL : L = Finsupp.linearCombination k P := by
    apply Finsupp.lhom_ext
    intro w r
    let xs := FreeMonoid.toList w
    have hw : E.symm (MonoidAlgebra.single w (1:k)) = normalizedCobCleanWord21 k u xs := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (normalizedCobCleanWordCoordinates_word21 u xs).symm
    have hr : E.symm (MonoidAlgebra.single w r) = r • normalizedCobCleanWord21 k u xs := by
      calc
        _ = E.symm (r • MonoidAlgebra.single w (1:k)) := by
          rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
        _ = _ := by rw [map_smul,hw]
    rw [Finsupp.linearCombination_single]
    change e (E.symm (MonoidAlgebra.single w r)) = r • P w
    rw [hr,map_smul]
  have hs : Finsupp.linearCombination k P (E x.val) ∈ LinearMap.range (cornerTag21 Y n) := by
    apply BarTriangular.combination_mem
    intro w hw
    have hn : normalizedCobCleanDegree21 u w = n :=
      (mem_normalizedCobIntegralPiece21 u n x.val).mp x.property w hw
    rw [← hn]
    exact nativeBlockEval_cleanWord_range21 Z j T (FreeMonoid.toList w)
  have hv : L (E x.val) = e x.val :=
    congrArg (fun a : NormalizedBlockAlgebra21 k u => e a) (E.symm_apply_apply x.val)
  obtain ⟨z,hz⟩ := hs
  have hread : L (E x.val) = Finsupp.linearCombination k P (E x.val) :=
    LinearMap.congr_fun hL (E x.val)
  exact ⟨z,(hz.trans hread.symm).trans hv⟩

#print axioms nativeBlockEval_cleanWord_range21
#print axioms nativeBlockEval_integral_range21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
