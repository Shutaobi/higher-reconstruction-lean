import HigherReconstruction.DiagonalBRTVCWActualRowHomConeSignedD31
import HigherReconstruction.DiagonalBRTVCWNativeSourceTensorQuasi31
import HigherReconstruction.DiagonalBRTVCWActualOmegaStagePreQuasiOfRows31
import HigherReconstruction.DiagonalBRTVCWCW73OfFixedStageQuasi31

/-! The CW73 first-derived fixed-stage witness for the actual
bounded Yoneda carrier. The proof uses the literal source tensor,
the signed actual Hom row cone, and the true finite-arity filtration,
with no added noetherian, finite-field-dimension or projective
hypothesis. This is not full faithfulness of the second Θ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Chain Quasi)
open DiagonalTriangle (mappingCone)
open DiagonalEnriched (Acyclic acyclic_cone quasi_of_acyclic)
open BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
open BoundedSingularPreStage (CW73_of_actual_stage_pre_quasi31 preChain)
open BoundedSourceTensor (sourceChain sourceChain_quasi31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem cwActualOmegaRowPre_quasi31 {A B : BoundedCoh R} (f : Chain A.cochain B.cochain)
    (hf : Quasi f) (T : BoundedCoh R) (p t : ℕ) :
    Quasi (omegaRowPreChain31 k f T p t) := by
  apply quasi_of_acyclic
  intro q a ha
  let b := cwRowConePack31 k f T p t (q+1) a
  have h : cwRowHomD31 k p t (q+1+1) b = 0 := by
    have he := cwRowConePack_d31 k f T p t (q+1) a
    rw [ha,cwRowConePack_zero31] at he
    exact neg_eq_zero.mp he.symm
  have hM : Acyclic (mappingCone (sourceChain k (A:=A) (B:=B) p f)) :=
    acyclic_cone _ (sourceChain_quasi31 k f hf p)
  let y := cwRowHomPrimitive31 k p t (q+1) b
  let z := cwRowConeUnpack31 k f T p t q (-y)
  refine ⟨z,?_⟩
  apply cwRowConePack_injective31 k f T p t (q+1)
  rw [cwRowConePack_d31]
  have hz : cwRowConePack31 k f T p t q z = -y := cwRowConePack_unpack31 k f T p t q (-y)
  rw [hz,cwRowHomD_neg31,neg_neg]
  exact cwRowHomPrimitive_d31 k hM p t (q+1) b h

theorem cwActualOmegaStagePre_quasi31 {A B : BoundedCoh R} (f : Chain A.cochain B.cochain)
    (hf : Quasi f) (T : BoundedCoh R) (t : ℕ) :
    Quasi (preChain k (A:=A) (B:=B) (C:=T) f t) :=
  omegaStagePre_quasi_of_rows31 k f T t (fun p => cwActualOmegaRowPre_quasi31 k f hf T p t)

theorem actualCW73FirstDerivedHomInvariant31 :
    CW73FirstDerivedHomInvariant31 k R := by
  apply CW73_of_actual_stage_pre_quasi31 k
  intro A B T f t hf
  exact cwActualOmegaStagePre_quasi31 k f hf T t

#print axioms cwActualOmegaRowPre_quasi31
#print axioms cwActualOmegaStagePre_quasi31
#print axioms actualCW73FirstDerivedHomInvariant31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
