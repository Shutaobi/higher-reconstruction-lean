import HigherReconstruction.DiagonalBRTVBoundedNativeCone31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeWordRules31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZeroCategory31

/-! If the literal cone of f belongs to K, the same native degree-zero
arrow has an explicit two-sided inverse in the actual word H⁰.
This asserts no identification with another quotient model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private theorem cw00 : (0:ℤ)+0=0 := by decide
private theorem cw0m : (0:ℤ)+(-1) = -1 := by decide
private theorem cwm0 : (-1:ℤ)+0 = -1 := by decide
private theorem cwm1 : (-1:ℤ)+1=0 := by decide
private theorem cw01 : (0:ℤ)+1=1 := by decide
private theorem cw10 : (1:ℤ)+0=1 := by decide

variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)
local notation "C₁" => NativeCone31.cone f hf
local notation "F₀" => zeroWord k K f
local notation "I₀" => zeroWord k K (NativeCone31.targetIn f hf)
local notation "P₁" => zeroWord k K (NativeCone31.sourceOut f hf)
local notation "Q₀" => zeroWord k K (NativeCone31.targetOut f hf)
local notation "Jₘ" => zeroWord k K (NativeCone31.sourceIn f hf)

private theorem coneWordI_closed :
    wordD31 k K (A:=B) (B:=C₁) 0 I₀ = 0 := by
  rw [zeroWord31_d, NativeCone31.targetIn_closed, zeroWord31_zero]

private theorem coneWordP_closed :
    wordD31 k K (A:=C₁) (B:=A) 1 P₁ = 0 := by
  rw [zeroWord31_d, NativeCone31.sourceOut_closed, zeroWord31_zero]

private theorem coneWordQ_d :
    wordD31 k K (A:=C₁) (B:=B) 0 Q₀ = -coneWordComp31 k K cw10 F₀ P₁ := by
  rw [zeroWord31_d, NativeCone31.targetOut_delta, zeroWord31_neg,
    coneWordComp31_zeroWords, regrade_refl_word]

private theorem coneWordJ_d :
    wordD31 k K (A:=A) (B:=C₁) (-1) Jₘ = coneWordComp31 k K cw00 I₀ F₀ := by
  rw [zeroWord31_d, NativeCone31.sourceIn_delta, coneWordComp31_zeroWords, regrade_refl_word]

private theorem coneWordPI_zero :
    coneWordComp31 k K cw01 P₁ I₀ = (0 : Word k K B A 1) := by
  rw [coneWordComp31_zeroWords, regrade_refl_word, NativeCone31.sourceOut_targetIn, zeroWord31_zero]

private theorem coneWordQI_id :
    coneWordComp31 k K cw00 Q₀ I₀ = zeroWord k K (idHom B) := by
  rw [coneWordComp31_zeroWords, regrade_refl_word, NativeCone31.targetOut_targetIn]

private theorem coneWordPJ_id :
    coneWordComp31 k K cwm1 P₁ Jₘ = zeroWord k K (idHom A) := by
  rw [coneWordComp31_zeroWords, regrade_refl_word, NativeCone31.sourceOut_sourceIn]

private def coneWordEI31 (hC : K C₁) : Word k K B C₁ (-1) :=
  coneWordComp31 k K cw0m (epsilonWord31 k K C₁ hC) I₀

private def coneWordPE31 (hC : K C₁) : Word k K C₁ A 0 :=
  coneWordComp31 k K cwm1 P₁ (epsilonWord31 k K C₁ hC)

/-- p ε i on the actual K-cone, not a hypothetical inverse parameter. -/
def nativeConeInverseWord31 (hC : K C₁) : Word k K B A 0 :=
  coneWordComp31 k K cwm1 P₁ (coneWordEI31 k K f hf hC)

private theorem coneWordEI31_d (hC : K C₁) :
    wordD31 k K (A:=B) (B:=C₁) (-1) (coneWordEI31 k K f hf hC) = I₀ := by
  unfold coneWordEI31
  rw [coneWordComp31_d k K cw0m, epsilonWord31_d_identity k K C₁ hC, coneWordI_closed k K f hf,
    coneWordComp31_zero_right, smul_zero, add_zero, coneWordComp31_id_left]

private theorem coneWordPE31_d (hC : K C₁) :
    wordD31 k K (A:=C₁) (B:=A) 0 (coneWordPE31 k K f hf hC) = -P₁ := by
  unfold coneWordPE31
  rw [coneWordComp31_d k K cwm1, coneWordP_closed k K f hf, epsilonWord31_d_identity k K C₁ hC,
    coneWordComp31_zero_left]
  change (0 : Word k K C₁ A 1) + degreeSign k 1 •
    coneWordComp31 k K cw01 P₁ (zeroWord k K (idHom C₁)) = -P₁
  calc
    _ = degreeSign k 1 • coneWordComp31 k K cw01 P₁ (zeroWord k K (idHom C₁)) := zero_add _
    _ = degreeSign k 1 • P₁ := congrArg (fun w : Word k K C₁ A 1 => degreeSign k 1 • w)
      (coneWordComp31_id_right k K cw01 P₁)
    _ = _ := by
      have hs : degreeSign k (1:ℤ) = -1 := by simp [degreeSign]
      rw [hs, neg_smul, one_smul]

theorem nativeConeInverseWord31_closed (hC : K C₁) :
    wordD31 k K (A:=B) (B:=A) 0 (nativeConeInverseWord31 k K f hf hC) = 0 := by
  unfold nativeConeInverseWord31
  rw [coneWordComp31_d k K cwm1, coneWordP_closed k K f hf, coneWordEI31_d k K f hf hC,
    coneWordComp31_zero_left]
  change (0 : Word k K B A 1) + degreeSign k 1 • coneWordComp31 k K cw01 P₁ I₀ = 0
  calc
    _ = degreeSign k 1 • coneWordComp31 k K cw01 P₁ I₀ := zero_add _
    _ = degreeSign k 1 • (0 : Word k K B A 1) :=
      congrArg (fun w : Word k K B A 1 => degreeSign k 1 • w) (coneWordPI_zero k K f hf)
    _ = _ := smul_zero _

def nativeConePrimitiveA31 (hC : K C₁) : Word k K A A (-1) :=
  coneWordComp31 k K cwm0 (coneWordPE31 k K f hf hC) Jₘ

def nativeConePrimitiveB31 (hC : K C₁) : Word k K B B (-1) :=
  coneWordComp31 k K cwm0 Q₀ (coneWordEI31 k K f hf hC)

private theorem coneWordPEI31 (hC : K C₁) :
    coneWordComp31 k K cw00 (coneWordPE31 k K f hf hC) I₀ =
      nativeConeInverseWord31 k K f hf hC := by
  exact coneWordComp31_assoc k K cwm1 cw00 cw0m cwm1 P₁ (epsilonWord31 k K C₁ hC) I₀

theorem nativeConePrimitiveA31_d (hC : K C₁) :
    wordBoundaryRaw0_31 k K A A (nativeConePrimitiveA31 k K f hf hC) =
      wordComp0_31 k K A B A (nativeConeInverseWord31 k K f hf hC) F₀ -
        zeroWord k K (idHom A) := by
  change wordD31 k K (A:=A) (B:=A) (-1) (nativeConePrimitiveA31 k K f hf hC) =
    wordComp0_31 k K A B A (nativeConeInverseWord31 k K f hf hC) F₀ -
      zeroWord k K (idHom A)
  unfold nativeConePrimitiveA31
  rw [coneWordComp31_d k K cwm0, coneWordPE31_d k K f hf hC, coneWordJ_d k K f hf,
    coneWordComp31_neg_left, coneWordPJ_id k K f hf]
  have hs : degreeSign k (0:ℤ) = 1 := by simp [degreeSign]
  rw [hs, one_smul]
  rw [← coneWordComp31_assoc k K cw00 cw00 cw00 cw00 (coneWordPE31 k K f hf hC) I₀ F₀,
    coneWordPEI31 k K f hf hC, coneWordComp31_comp0]
  abel

theorem nativeConePrimitiveB31_d (hC : K C₁) :
    wordBoundaryRaw0_31 k K B B (nativeConePrimitiveB31 k K f hf hC) =
      zeroWord k K (idHom B) -
        wordComp0_31 k K B A B F₀ (nativeConeInverseWord31 k K f hf hC) := by
  change wordD31 k K (A:=B) (B:=B) (-1) (nativeConePrimitiveB31 k K f hf hC) =
    zeroWord k K (idHom B) -
      wordComp0_31 k K B A B F₀ (nativeConeInverseWord31 k K f hf hC)
  unfold nativeConePrimitiveB31
  rw [coneWordComp31_d k K cwm0, coneWordQ_d k K f hf, coneWordEI31_d k K f hf hC,
    coneWordComp31_neg_left, coneWordQI_id k K f hf]
  have hs : degreeSign k (0:ℤ) = 1 := by simp [degreeSign]
  rw [hs, one_smul]
  rw [coneWordComp31_assoc k K cw10 cwm1 cwm1 cw00 F₀ P₁ (coneWordEI31 k K f hf hC)]
  change -coneWordComp31 k K cw00 F₀ (nativeConeInverseWord31 k K f hf hC) +
    zeroWord k K (idHom B) = _
  rw [coneWordComp31_comp0]
  abel

private theorem nativeConeBoundaryClassEq31 (x y : wordCycles0_31 k K A B) (v : Word k K A B (-1))
    (h : wordBoundaryRaw0_31 k K A B v = x.val-y.val) :
    wordHZeroClass31 k K A B x = wordHZeroClass31 k K A B y := by
  have hz : wordHZeroClass31 k K A B (x-y) = 0 := by
    change (wordBoundaries0_31 k K A B).mkQ (x-y) = 0
    apply (Submodule.Quotient.mk_eq_zero (wordBoundaries0_31 k K A B)).mpr
    exact ⟨v, Subtype.ext h⟩
  exact sub_eq_zero.mp ((map_sub (wordHZeroClass31 k K A B) x y).symm.trans hz)

def nativeConeForwardClass31 : WordHZero31 k K A B :=
  wordHZeroClass31 k K A B (wordZeroCycle31 k K f hf)

def nativeConeInverseClass31 (hC : K C₁) : WordHZero31 k K B A :=
  wordHZeroClass31 k K B A ⟨nativeConeInverseWord31 k K f hf hC,
    LinearMap.mem_ker.mpr (nativeConeInverseWord31_closed k K f hf hC)⟩

theorem nativeConeInverse_left31 (hC : K C₁) :
    wordHZeroComp31 k K A B A (nativeConeInverseClass31 k K f hf hC)
      (nativeConeForwardClass31 k K f hf) = wordHZeroIdentity31 k K A := by
  unfold nativeConeForwardClass31 nativeConeInverseClass31 wordHZeroIdentity31
  rw [wordHZeroComp31_class]
  exact nativeConeBoundaryClassEq31 k K _ _ (nativeConePrimitiveA31 k K f hf hC)
    (nativeConePrimitiveA31_d k K f hf hC)

theorem nativeConeInverse_right31 (hC : K C₁) :
    wordHZeroComp31 k K B A B (nativeConeForwardClass31 k K f hf)
      (nativeConeInverseClass31 k K f hf hC) = wordHZeroIdentity31 k K B := by
  unfold nativeConeForwardClass31 nativeConeInverseClass31 wordHZeroIdentity31
  rw [wordHZeroComp31_class]
  exact (nativeConeBoundaryClassEq31 k K _ _ (nativeConePrimitiveB31 k K f hf hC)
    (nativeConePrimitiveB31_d k K f hf hC)).symm

theorem nativeConeForwardClass31_isIso (hC : K C₁) :
    IsIso (show (⟨A⟩ : WordHZeroObj31 k K) ⟶ (⟨B⟩ : WordHZeroObj31 k K) from
      nativeConeForwardClass31 k K f hf) :=
  ⟨⟨(show (⟨B⟩ : WordHZeroObj31 k K) ⟶ (⟨A⟩ : WordHZeroObj31 k K) from
    nativeConeInverseClass31 k K f hf hC),
    nativeConeInverse_left31 k K f hf hC, nativeConeInverse_right31 k K f hf hC⟩⟩

open SYStalk.StalkBounded in
theorem wordHZeroOrdinary31_isIso_of_cone {M N : Coh R} (a : M.M →ₗ[R] N.M)
    (h : K (NativeCone31.cone (ordinary a).val (ordinary a).property)) :
    IsIso (show (⟨object M⟩ : WordHZeroObj31 k K) ⟶ (⟨object N⟩ : WordHZeroObj31 k K)
      from wordHZeroOrdinary31 k K a) :=
  nativeConeForwardClass31_isIso k K (ordinary a).val (ordinary a).property h

#print axioms nativeConeInverseWord31_closed
#print axioms nativeConePrimitiveA31_d
#print axioms nativeConePrimitiveB31_d
#print axioms nativeConeInverse_left31
#print axioms nativeConeInverse_right31
#print axioms nativeConeForwardClass31_isIso
#print axioms wordHZeroOrdinary31_isIso_of_cone
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
