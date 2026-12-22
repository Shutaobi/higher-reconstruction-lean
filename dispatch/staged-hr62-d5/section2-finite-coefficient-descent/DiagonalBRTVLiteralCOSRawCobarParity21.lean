import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21
import HigherReconstruction.BarDesuspension

/-! Parity of the literal raw block algebra, without a square-zero
claim. Words are taken in their actual ordered product, and the
unit/high checks below are checks of the parity entry only. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobParity_comp_self21 :
    (rawCobParity21 k J).comp (rawCobParity21 k J) = AlgHom.id k (RawBlockAlgebra21 k J) := by
  apply FreeAlgebra.hom_ext
  funext b
  change rawCobParity21 k J (rawCobParity21 k J (bareBlock21 k b)) = bareBlock21 k b
  rw [rawCobParity_block21,map_smul,rawCobParity_block21]
  exact BarDesuspension.sign_smul_involutive _ _

def rawCobBlockWord21 (k : Type) [Field k] (bs : List (NonemptyBlock21 J)) :
    RawBlockAlgebra21 k J :=
  (bs.map (bareBlock21 k)).prod

def rawCobBlockWeight21 (bs : List (NonemptyBlock21 J)) : ℤ :=
  (bs.map fun b => degree (susp J) b.val + 1).sum

theorem rawCobParity_onWord21 (bs : List (NonemptyBlock21 J)) :
    rawCobParity21 k J (rawCobBlockWord21 k bs) =
      koszulSign k (rawCobBlockWeight21 bs) • rawCobBlockWord21 k bs := by
  induction bs with
  | nil =>
    change rawCobParity21 k J 1 = koszulSign k 0 • 1
    rw [map_one,BarDesuspension.sign_zero,one_smul]
  | cons b bs ih =>
    change rawCobParity21 k J (bareBlock21 k b * rawCobBlockWord21 k bs) =
      koszulSign k ((degree (susp J) b.val + 1) + rawCobBlockWeight21 bs) •
        (bareBlock21 k b * rawCobBlockWord21 k bs)
    have h : koszulSign k ((degree (susp J) b.val + 1) + rawCobBlockWeight21 bs) =
        koszulSign k (degree (susp J) b.val + 1) * koszulSign k (rawCobBlockWeight21 bs) := by
      rw [koszulSign_add]
    rw [map_mul,rawCobParity_block21,ih,h,smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]

theorem rawCobParity_unitBlock21 (u : Sigma J) {m : Ops k (Sigma J)}
    (st : StrictMinimal (susp J) u m) :
    rawCobParity21 k J (bareBlock21 k (unitBlock21 u)) = bareBlock21 k (unitBlock21 u) := by
  have h : degree (susp J) [u] = -1 := by
    simpa [degree] using st.unit_degree ()
  have h₀ : degree (susp J) (unitBlock21 u).val + 1 = 0 := by
    change degree (susp J) [u] + 1 = 0
    omega
  rw [rawCobParity_block21,h₀,BarDesuspension.sign_zero,one_smul]

theorem rawCobParity_unitProjection21 (u : Sigma J) {m : Ops k (Sigma J)}
    (st : StrictMinimal (susp J) u m) :
    normalizedBlockMk21 (k:=k) u (rawCobParity21 k J (bareBlock21 k (unitBlock21 u))) = 1 :=
  (congrArg (fun z => normalizedBlockMk21 (k:=k) u z) (rawCobParity_unitBlock21 u st)).trans
    (normalizedBlock_unit21 (k:=k) u)

theorem rawCobParity_highProjection21 (u : Sigma J) (b : NonemptyBlock21 J)
    (hu : u ∈ b.val) (hn : 2 ≤ b.val.length) :
    normalizedBlockMk21 (k:=k) u (rawCobParity21 k J (bareBlock21 k b)) = 0 := by
  have e : normalizedBlockMk21 (k:=k) u (bareBlock21 k b) = 0 :=
    normalizedBlock_high21 (k:=k) u b hu hn
  rw [rawCobParity_block21,map_smul,e,smul_zero]

#print axioms rawCobParity_comp_self21
#print axioms rawCobParity_onWord21
#print axioms rawCobParity_unitProjection21
#print axioms rawCobParity_highProjection21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
