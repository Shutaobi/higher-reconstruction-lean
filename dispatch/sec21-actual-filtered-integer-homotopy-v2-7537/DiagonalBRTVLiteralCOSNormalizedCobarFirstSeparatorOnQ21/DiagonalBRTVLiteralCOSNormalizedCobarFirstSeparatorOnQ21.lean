import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerFirstSeparatorCoefficients21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMonomialProduct21

/-! The actual first-separator linear map in the original normalized
algebra, via its checked clean coordinates. Removing the first
separator of a singleton-leading pair commutes with every suffix,
not only with another monomial. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobFirstSeparatorOnQ21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u →ₗ[k] NormalizedBlockAlgebra21 k u :=
  let E := normalizedCobCleanWordCoordinates21 k u
  E.symm.toLinearEquiv.toLinearMap.comp
    ((normalizedCobFirstSeparatorCoordinates21 k u).comp E.toLinearEquiv.toLinearMap)

theorem normalizedCobFirstSeparatorOnQ_cut21 (a b : CleanBlock21 u) (ha : a.val.val.length = 1)
    (xs : List (CleanBlock21 u)) :
    normalizedCobFirstSeparatorOnQ21 k u (normalizedCobCleanWord21 k u (a::b::xs)) =
      koszulSign k (normalizedCobCleanBlockDegree21 a) •
        normalizedCobCleanWord21 k u (normalizedCobMergeLeadingClean21 u a b::xs) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  apply E.injective
  change E (E.symm (normalizedCobFirstSeparatorCoordinates21 k u
    (E (normalizedCobCleanWord21 k u (a::b::xs))))) = E (_ • _)
  rw [AlgEquiv.apply_symm_apply,normalizedCobCleanWordCoordinates_word21,
    map_smul,normalizedCobCleanWordCoordinates_word21]
  change normalizedCobFirstSeparatorCoordinates21 k u
    (Finsupp.single (FreeMonoid.ofList (a::b::xs)) (1:k)) = _
  rw [normalizedCobFirstSeparatorCoordinates_single21,one_smul]
  exact normalizedCobFirstSeparatorWord_cut21 u a b xs ha

private def normalizedCobLeftTimes21 (x : NormalizedBlockAlgebra21 k u) :
    NormalizedBlockAlgebra21 k u →ₗ[k] NormalizedBlockAlgebra21 k u where
  toFun y := x*y
  map_add' y z := mul_add x y z
  map_smul' r y := by
    exact (show x * (r • y) = r • (x*y) from by rw [mul_smul_comm])

theorem normalizedCobFirstSeparatorOnQ_leftPair21 (a b : CleanBlock21 u) (ha : a.val.val.length = 1)
    (y : NormalizedBlockAlgebra21 k u) :
    normalizedCobFirstSeparatorOnQ21 k u
      (normalizedBlock21 (k:=k) u a.val * (normalizedBlock21 (k:=k) u b.val * y)) =
    koszulSign k (normalizedCobCleanBlockDegree21 a) •
      (normalizedBlock21 (k:=k) u (normalizedCobMergeLeadingClean21 u a b).val * y) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let h := normalizedCobFirstSeparatorOnQ21 k u
  let e : k := koszulSign k (normalizedCobCleanBlockDegree21 a)
  let c := normalizedCobMergeLeadingClean21 u a b
  let L := normalizedCobLeftTimes21 u (normalizedCobCleanWord21 k u [a,b])
  let R := e • normalizedCobLeftTimes21 u (normalizedCobCleanWord21 k u [c])
  have hLR : h.comp (L.comp E.symm.toLinearEquiv.toLinearMap) =
      R.comp E.symm.toLinearEquiv.toLinearMap := by
    apply Finsupp.lhom_ext
    intro w r
    let xs := FreeMonoid.toList w
    have hE : E.symm (MonoidAlgebra.single w (1:k)) = normalizedCobCleanWord21 k u xs := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (normalizedCobCleanWordCoordinates_word21 u xs).symm
    have hr : E.symm (MonoidAlgebra.single w r) = r • normalizedCobCleanWord21 k u xs := by
      calc
        _ = E.symm (r • MonoidAlgebra.single w (1:k)) := by
          rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
        _ = _ := by rw [map_smul,hE]
    change h (normalizedCobCleanWord21 k u [a,b] * E.symm (MonoidAlgebra.single w r)) =
      e • (normalizedCobCleanWord21 k u [c] * E.symm (MonoidAlgebra.single w r))
    rw [hr]
    calc
      _ = r • (e • normalizedCobCleanWord21 k u (c::xs)) := by
        rw [mul_smul_comm,map_smul,← normalizedCobCleanWord_append21 u [a,b] xs]
        exact congrArg (fun z : NormalizedBlockAlgebra21 k u => r • z)
          (normalizedCobFirstSeparatorOnQ_cut21 u a b ha xs)
      _ = _ := by
        rw [mul_smul_comm,← normalizedCobCleanWord_append21 u [c] xs,smul_comm r e]
        simp only [List.cons_append,List.nil_append]
  have hp := LinearMap.congr_fun hLR (E y)
  change h (normalizedCobCleanWord21 k u [a,b] * E.symm (E y)) =
    e • (normalizedCobCleanWord21 k u [c] * E.symm (E y)) at hp
  rw [AlgEquiv.symm_apply_apply] at hp
  change h ((normalizedBlock21 (k:=k) u a.val * (normalizedBlock21 (k:=k) u b.val * 1))*y) =
    e • ((normalizedBlock21 (k:=k) u c.val * 1)*y) at hp
  simp only [mul_one,mul_assoc] at hp
  exact hp

#print axioms normalizedCobFirstSeparatorOnQ_cut21
#print axioms normalizedCobFirstSeparatorOnQ_leftPair21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
