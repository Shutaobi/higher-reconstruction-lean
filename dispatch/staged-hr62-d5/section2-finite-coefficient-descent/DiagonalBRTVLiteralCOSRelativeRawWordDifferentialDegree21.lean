import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawBlockDifferentialDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralImage21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeParityInduction21

/-! Degree +1 on the same raw mixed cobar's ordered words, hence on every
finite homogeneous combination in its own raw coordinates. The projected
conclusion is on raw representatives only and does not descend a map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeRawIntegralPiece_dWord21 {m : Ops K S.labels.Label}
    (hm : ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m))
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobDifferential21 (relativeRawOps21 S m) (rawCobBlockWord21 K bs) ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (rawCobBlockWeight21 bs + 1) := by
  induction bs with
  | nil =>
    change rawCobDifferential21 (relativeRawOps21 S m) 1 ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (0+1)
    rw [rawCobDifferential_one21]
    exact Submodule.zero_mem _
  | cons b bs ih =>
    let i := rawCobGeneratorWeight21 b
    let j := rawCobBlockWeight21 bs
    have hb : rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b) ∈
        rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (i+1) :=
      relativeRawIntegralPiece_dBlock21 S K hm b
    have htail : rawCobBlockWord21 K bs ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) j :=
      rawCobIntegralPiece_word21 (k:=K) bs
    have hσ : rawCobParity21 K (relativeRawDegreeIndex21 S) (bareBlock21 K b) ∈
        rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) i := by
      rw [rawCobParity_block21]
      exact Submodule.smul_mem _ _ (relativeRawIntegralPiece_block21 S K b)
    have h₁ : (i+1)+j = (i+j)+1 := by omega
    have h₂ : i+(j+1) = (i+j)+1 := (add_assoc _ _ _).symm
    change rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b * rawCobBlockWord21 K bs) ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) ((i+j)+1)
    rw [rawCobDifferential_leibniz21]
    apply Submodule.add_mem
    · rw [← h₁]
      exact rawCobIntegralPiece_mul21 hb htail
    · rw [← h₂]
      exact rawCobIntegralPiece_mul21 hσ ih

theorem relativeRawDifferential_wordCoefficients21 (m : Ops K S.labels.Label)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    rawCobDifferential21 (relativeRawOps21 S m) x =
      Finsupp.linearCombination K
        (fun w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S)) =>
          rawCobDifferential21 (relativeRawOps21 S m) (rawCobBlockWord21 K (FreeMonoid.toList w)))
        (rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S) x) := by
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  let d := rawCobDifferential21 (relativeRawOps21 S m)
  let f (w : FreeMonoid (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :=
    d (rawCobBlockWord21 K (FreeMonoid.toList w))
  have h : d.comp e.symm.toLinearEquiv.toLinearMap = Finsupp.linearCombination K f := by
    apply HHBarMap.ext_word
    intro w
    have he : e.symm (word w) = rawCobBlockWord21 K w := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (rawCobWordCoordinates_word21 (k:=K) w).symm
    calc
      _ = d (rawCobBlockWord21 K w) := congrArg d he
      _ = (1 : K) • f (FreeMonoid.ofList w) := (one_smul K _).symm
      _ = _ := (Finsupp.linearCombination_single (v:=f) K 1 (FreeMonoid.ofList w)).symm
  have hread := LinearMap.congr_fun h (e x)
  change d (e.symm (e x)) = _ at hread
  rw [AlgEquiv.symm_apply_apply] at hread
  exact hread

theorem relativeRawDifferential_integral21 {m : Ops K S.labels.Label}
    (hm : ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m))
    {n : ℤ} {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    rawCobDifferential21 (relativeRawOps21 S m) x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) (n+1) := by
  rw [relativeRawDifferential_wordCoefficients21 S K m x]
  apply BarTriangular.combination_mem
  intro w hw
  have hn := (mem_rawCobIntegralPiece21 (k:=K) n x).mp hx w hw
  rw [← hn]
  exact relativeRawIntegralPiece_dWord21 S K hm (FreeMonoid.toList w)

theorem relativeRawProjectedDifferential_degree21 {m : Ops K S.labels.Label}
    (hm : ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m))
    {n : ℤ} {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) ∈
      relativeNormalIntegralImage21 S K (n+1) :=
  relativeNormalIntegralImage_mk21 S K (relativeRawDifferential_integral21 S K hm hx)

#print axioms relativeRawIntegralPiece_dWord21
#print axioms relativeRawDifferential_wordCoefficients21
#print axioms relativeRawDifferential_integral21
#print axioms relativeRawProjectedDifferential_degree21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
