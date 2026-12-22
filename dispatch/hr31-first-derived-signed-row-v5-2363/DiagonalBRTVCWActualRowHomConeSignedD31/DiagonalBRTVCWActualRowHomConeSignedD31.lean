import HigherReconstruction.DiagonalBRTVCWActualRowHomConePack31

/-! Signed differential compatibility of the explicit two-summand
identification. The shift contributes a minus; the sign on the
second summand is the literal internalSign on the same carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Chain)
open DiagonalTriangle (mappingCone)
open BoundedSourceTensor (source sourceChain)
open BoundedSingularStage (idx)
open BoundedSingularInternal (postD preCast move_comp omegaD_move)
open BoundedInternal (internalSign)
open BoundedInternalSquare (sign_succ)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}
variable (f : Chain A.cochain B.cochain) (T : BoundedCoh R) (p t : ℕ)
local notation "U" => source k A p
local notation "V" => source k B p
local notation "M" => mappingCone (sourceChain k (A:=A) (B:=B) p f)
local notation "D" => ActualOmegaRowCone31 k f T t p

private theorem cwRowCone_post_pre31 (q i : ℤ)
    (x : stage k (T.term (idx q p t (i+1))) t) :
    postD k T (q+1) p t i (preCast k T q p t i x) =
      preCast k T (q+1) p t i (postD k T q p t (i+1) x) := by
  simp only [postD,preCast,LinearMap.comp_apply,omegaD_move,move_comp]

private theorem cwFiveAddPermutation31 {E : Type u} [AddCommGroup E] (a b c d e : E) :
    a + (b + (c + (d+e))) = a + (c + (e + (b+d))) := by
  ac_rfl

theorem cwRowConePack_d31 (q : ℤ) (a : (D).X q) :
    cwRowConePack31 k f T p t (q+1) ((D).d q a) =
      -cwRowHomD31 k p t (q+1) (cwRowConePack31 k f T p t q a) := by
  funext i
  apply LinearMap.ext
  rintro ⟨y,x⟩
  change cwRowConePack31 k f T p t (q+1) ((D).d q a) i (y,x) =
      -(cwRowHomD31 k p t (q+1) (cwRowConePack31 k f T p t q a) i (y,x))
  have hcone : (M).d i (y,x) =
    ((V).d i y + (sourceChain k (A:=A) (B:=B) p f).app (i+1) x, -(U).d (i+1) x) := rfl
  rw [cwRowHomD_apply31,hcone]
  simp only [cwRowConePack_apply31]
  change -(omegaRowD31 k B T p t (q+1) a.2 i y) +
      internalSign k (q+1) p • preCast k T (q+1) p t i
        ((omegaRowD31 k A T p t q a.1 +
          omegaRowPreMap31 k f T p t (q+1) a.2) (i+1) x) =
    -(postD k T (q+1) p t i (a.2 i y + internalSign k q p • preCast k T q p t i (a.1 (i+1) x)) -
      internalSign k (q+1) p • preCast k T (q+1) p t i
        ((a.2 (i+1)) ((V).d i y + (sourceChain k (A:=A) (B:=B) p f).app (i+1) x) +
         internalSign k q p • preCast k T q p t (i+1) (a.1 (i+1+1) (-(U).d (i+1) x))))
  have hB : omegaRowD31 k B T p t (q+1) a.2 =
      cwRowHomD31 k (X:=V) (T:=T) p t (q+1) a.2 := omegaRowD_read_source31 k B T p t (q+1) a.2
  have hA : omegaRowD31 k A T p t q a.1 =
      cwRowHomD31 k (X:=U) (T:=T) p t q a.1 := omegaRowD_read_source31 k A T p t q a.1
  rw [hB,hA]
  simp only [Pi.add_apply,LinearMap.add_apply,omegaRowPre_read_source31]
  unfold cwRowHomD31
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_add,map_sub,map_smul,map_neg,smul_add,smul_sub,smul_neg]
  rw [cwRowCone_post_pre31,sign_succ]
  simp only [neg_smul]
  abel_nf
  exact cwFiveAddPermutation31 _ _ _ _ _

theorem cwRowHomD_neg31 {X : DiagonalTower.Cochain.{u,u} k} {T₀ : BoundedCoh R}
    (p₀ t₀ : ℕ) (q : ℤ) (a : CWRowHom31 k X T₀ p₀ t₀ q) :
    cwRowHomD31 k p₀ t₀ q (-a) = -cwRowHomD31 k p₀ t₀ q a := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [cwRowHomD_apply31,Pi.neg_apply,LinearMap.neg_apply,map_neg,smul_neg]
  abel

#print axioms cwRowConePack_d31
#print axioms cwRowHomD_neg31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
