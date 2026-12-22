import HigherReconstruction.DiagonalIntegerSign
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordParity21

/-! The very same parity algebra map is the intrinsic degree sign on an
entire integral piece, not only on generators. The Finsupp test is
applied in the actual clean-word coordinates and only on their support. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobParity_integral21 (st : StrictMinimal (susp J) u m)
    {n : ℤ} {x : NormalizedBlockAlgebra21 k u} (hx : x ∈ normalizedCobIntegralPiece21 k u n) :
    normalizedCobParity21 u st x = koszulSign k n • x := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let S : NormalizedBlockAlgebra21 k u →ₗ[k] NormalizedBlockAlgebra21 k u :=
    (normalizedCobParity21 u st).toLinearMap - koszulSign k n • LinearMap.id
  let L : Words k (CleanBlock21 u) →ₗ[k] Words k (CleanBlock21 u) :=
    E.toLinearEquiv.toLinearMap.comp (S.comp E.symm.toLinearEquiv.toLinearMap)
  have hL : L (E x) ∈ (⊥ : Submodule k (Words k (CleanBlock21 u))) := by
    apply BarTriangular.map_mem_of_single
    intro w hw
    let y := normalizedCobCleanWord21 k u (FreeMonoid.toList w)
    have hdeg : degree (normalizedCobCleanBlockDegree21 (u:=u)) (FreeMonoid.toList w) = n :=
      (mem_normalizedCobIntegralPiece21 u n x).mp hx w hw
    have hw' : E.symm (MonoidAlgebra.single w (1:k)) = y := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (normalizedCobCleanWordCoordinates_word21 (k:=k) u (FreeMonoid.toList w)).symm
    have hy : S y = 0 := by
      change normalizedCobParity21 u st y - koszulSign k n • y = 0
      apply sub_eq_zero.mpr
      exact (normalizedCobParity_cleanWord21 u st (FreeMonoid.toList w)).trans
        (congrArg (fun a : ℤ => koszulSign k a • y) hdeg)
    have hz : L (MonoidAlgebra.single w (1:k)) = 0 := by
      change E (S (E.symm (MonoidAlgebra.single w (1:k)))) = 0
      rw [hw',hy,map_zero]
    simpa only [Submodule.mem_bot] using hz
  have h0 : E (S (E.symm (E x))) = 0 := by
    simpa only [Submodule.mem_bot] using hL
  rw [AlgEquiv.symm_apply_apply] at h0
  have hS : S x = 0 := E.injective (h0.trans (map_zero E).symm)
  exact sub_eq_zero.mp hS

theorem normalizedCobParity_integralTwist21 (st : StrictMinimal (susp J) u m)
    (n : ℤ) (x : normalizedCobIntegralPiece21 k u n) :
    normalizedCobParity21 u st x.val = DiagonalWeights.twist n x.val := by
  rw [normalizedCobParity_integral21 u st x.property]
  by_cases h : n%2 = 0
  · simp only [koszulSign,DiagonalWeights.twist,if_pos h,one_smul]
  · simp only [koszulSign,DiagonalWeights.twist,if_neg h]
    let Q := NormalizedBlockAlgebra21 k u
    let a : Q := x.val
    have hC : algebraMap k Q (-(1:k)) = -(1:Q) :=
      (map_neg (algebraMap k Q) (1:k)).trans
        (congrArg (fun b : Q => -b) (map_one (algebraMap k Q)))
    calc
      (-(1:k)) • a = algebraMap k Q (-(1:k)) * a := Algebra.smul_def _ _
      _ = -(1:Q)*a := congrArg (fun b : Q => b*a) hC
      _ = -(1*a) := neg_mul (1:Q) a
      _ = -a := congrArg (fun b : Q => -b) (one_mul a)

#print axioms normalizedCobParity_integral21
#print axioms normalizedCobParity_integralTwist21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
