import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalCleanWordD21

/-! Extend the already proved original clean-word differential identity
linearly to the literal normalized quotient. We use its actual clean-word
coordinate equivalence, not a different free algebra or an assumed
cochain map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem nativeBlockEval_differentialMap21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) :
    (nativeBlockEval21 Z j T).toLinearMap.comp (normalizedCobDifferential21 (⟨0,j⟩ : Sigma J) st) =
      (cornerTotalDifferential21 Y).comp (nativeBlockEval21 Z j T).toLinearMap := by
  let u : Sigma J := ⟨0,j⟩
  let Q := NormalizedBlockAlgebra21 k u
  let E := normalizedCobCleanWordCoordinates21 k u
  let U : Words k (CleanBlock21 u) →ₗ[k] Q := E.symm.toLinearEquiv.toLinearMap
  let L : Q →ₗ[k] CornerTotal21 Y :=
    (nativeBlockEval21 Z j T).toLinearMap.comp (normalizedCobDifferential21 u st)
  let R : Q →ₗ[k] CornerTotal21 Y :=
    (cornerTotalDifferential21 Y).comp (nativeBlockEval21 Z j T).toLinearMap
  have hLR : L.comp U = R.comp U := by
    apply Finsupp.lhom_ext
    intro w a
    let ws := FreeMonoid.toList w
    let x : Q := normalizedCobCleanWord21 k u ws
    have hX : U (MonoidAlgebra.single w (1:k)) = x := by
      change E.symm (MonoidAlgebra.single w (1:k)) = x
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (normalizedCobCleanWordCoordinates_word21 (k:=k) u ws).symm
    have hs : (Finsupp.single w a : Words k (CleanBlock21 u)) =
        a • MonoidAlgebra.single w (1:k) := by
      rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    have hU : U (Finsupp.single w a) = a • x :=
      (congrArg U hs).trans ((map_smul U a _).trans (congrArg (fun z : Q => a • z) hX))
    have hx : L x = R x := nativeBlockEval_cleanWord_d21 Z j T st ws
    calc
      (L.comp U) (Finsupp.single w a) = L (a • x) := congrArg L hU
      _ = a • L x := map_smul L a x
      _ = a • R x := congrArg (fun z : CornerTotal21 Y => a • z) hx
      _ = R (a • x) := (map_smul R a x).symm
      _ = (R.comp U) (Finsupp.single w a) := congrArg R hU.symm
  change L = R
  apply LinearMap.ext
  intro x
  have h : U (E x) = x := E.symm_apply_apply x
  exact (congrArg L h).symm.trans ((LinearMap.congr_fun hLR (E x)).trans (congrArg R h))

theorem nativeBlockEval_differential21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m)
    (x : NormalizedBlockAlgebra21 k (⟨0,j⟩ : Sigma J)) :
    nativeBlockEval21 Z j T (normalizedCobDifferential21 (⟨0,j⟩ : Sigma J) st x) =
      cornerTotalDifferential21 Y (nativeBlockEval21 Z j T x) :=
  LinearMap.congr_fun (nativeBlockEval_differentialMap21 Z j T st) x

#print axioms nativeBlockEval_differentialMap21
#print axioms nativeBlockEval_differential21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
