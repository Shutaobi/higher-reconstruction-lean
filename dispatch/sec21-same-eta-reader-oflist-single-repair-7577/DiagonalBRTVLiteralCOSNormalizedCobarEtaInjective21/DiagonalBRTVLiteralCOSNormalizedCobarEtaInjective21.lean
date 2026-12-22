import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaChain21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorPairCoordinates21

/-! Recover each letter of the original eta from its actual clean
coordinates. The empty clean word recovers the marked unit letter;
a clean singleton recovers its original letter. Finite-support
linearity then proves injectivity of the same eta, with no peel. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {J : ℤ → Type}

private def etaOriginalBasisReader21 (k : Type) [Field k] (u : Sigma J) :
    List (CleanBlock21 u) → Letters k (Sigma J)
  | [] => Finsupp.single u 1
  | [b] => match b.val.val with
    | [a] => Finsupp.single a 1
    | _ => 0
  | _ => 0

private def etaOriginalCoordinateReader21 (k : Type) [Field k] (u : Sigma J) :
    Words k (CleanBlock21 u) →ₗ[k] Letters k (Sigma J) :=
  Finsupp.linearCombination k (fun w => etaOriginalBasisReader21 k u (FreeMonoid.toList w))

variable {k : Type} [Field k] (u : Sigma J)

private theorem etaOriginalCoordinateReader_word21 (xs : List (CleanBlock21 u)) :
    etaOriginalCoordinateReader21 k u (word (k:=k) xs) = etaOriginalBasisReader21 k u xs := by
  change Finsupp.linearCombination k
    (fun w : FreeMonoid (CleanBlock21 u) => etaOriginalBasisReader21 k u (FreeMonoid.toList w))
    (Finsupp.single (FreeMonoid.ofList xs) (1:k)) = _
  rw [Finsupp.linearCombination_single,one_smul,FreeMonoid.toList_ofList]

private theorem etaOriginalCoordinateReader_singleton21 (a : Sigma J) :
    etaOriginalCoordinateReader21 k u
      (normalizedCobCleanWordCoordinates21 k u (projectedCobOneBlock21 (k:=k) u [a])) =
      Finsupp.single a (1:k) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let R := etaOriginalCoordinateReader21 k u
  by_cases ha : a = u
  · subst a
    have h : E (projectedCobOneBlock21 (k:=k) u [u]) = word ([] : List (CleanBlock21 u)) :=
      (congrArg E (projectedCobOneBlock_unit21 (k:=k) u)).trans ((map_one E).trans word_nil.symm)
    exact (congrArg R h).trans (etaOriginalCoordinateReader_word21 u [])
  · let b := normalizedCobCleanSingleton21 u a ha
    have h : E (projectedCobOneBlock21 (k:=k) u [a]) = word [b] :=
      (congrArg E (projectedCobOneBlock_nonempty21 (k:=k) u [a] b.val.property)).trans
        (normalizedCobCleanWordCoordinates_block21 u b)
    exact (congrArg R h).trans (etaOriginalCoordinateReader_word21 u [b])

theorem normalizedCobEtaLinear_injective21 :
    Function.Injective (normalizedCobEtaLinear21 k u) := by
  let R := etaOriginalCoordinateReader21 k u
  let E := normalizedCobCleanWordCoordinates21 k u
  let L : Letters k (Sigma J) →ₗ[k] Letters k (Sigma J) :=
    R.comp (E.toLinearEquiv.toLinearMap.comp (normalizedCobEtaLinear21 k u))
  have h : L = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a r
    change R (E (normalizedCobEtaLinear21 k u (Finsupp.single a r))) = Finsupp.single a r
    rw [normalizedCobEtaLinear_single21,map_smul E,map_smul R,etaOriginalCoordinateReader_singleton21 u a,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  have hi : Function.LeftInverse (fun z : NormalizedBlockAlgebra21 k u => R (E z))
      (normalizedCobEtaLinear21 k u) := fun x => LinearMap.congr_fun h x
  exact hi.injective

variable {m : Ops k (Sigma J)}

theorem normalizedCobEtaAt_injective21 (st : StrictMinimal (susp J) u m) (i : ℤ) :
    Function.Injective ((normalizedCobEta21 u st).app i) := by
  intro x y h
  apply Subtype.ext
  apply normalizedCobEtaLinear_injective21 u
  have he := congrArg (fun z : normalizedCobIntegralPiece21 k u i => z.val) h
  exact (normalizedCobEtaAt_read21 u st i x).symm.trans (he.trans (normalizedCobEtaAt_read21 u st i y))

#print axioms normalizedCobEtaLinear_injective21
#print axioms normalizedCobEtaAt_injective21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
