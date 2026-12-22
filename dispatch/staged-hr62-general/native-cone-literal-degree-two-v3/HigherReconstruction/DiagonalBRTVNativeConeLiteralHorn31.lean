import HigherReconstruction.DiagonalBRTVBoundedQuotientConeInverse31
import HigherReconstruction.DiagonalBRTVBoundedNativeConeSplit31

/-!
An explicit unadjusted degree-minus-two witness on the same native
cone: minus targetOut * epsilon * sourceIn. It keeps the existing
native left homotopy and the negative of the existing native right
homotopy, in addition to the same actual inverse p epsilon i.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)

private theorem e00 : (0:ℤ)+0=0 := by decide
private theorem em0 : (-1:ℤ)+0=-1 := by decide
private theorem e0m : (0:ℤ)+(-1)=-1 := by decide
private theorem em1 : (-1:ℤ)+1=0 := by decide
private theorem e10 : (1:ℤ)+0=1 := by decide
private theorem emm : (-1:ℤ)+(-1)=-2 := by decide

local notation "C₀" => NativeCone31.cone f hf
local notation "F₀" => zeroWord k K f
local notation "I₀" => zeroWord k K (NativeCone31.targetIn f hf)
local notation "P₁" => zeroWord k K (NativeCone31.sourceOut f hf)
local notation "Q₀" => zeroWord k K (NativeCone31.targetOut f hf)
local notation "Jₘ" => zeroWord k K (NativeCone31.sourceIn f hf)

private theorem literalHorn_add_left31 {X Y Z : BoundedCoh R}
    {p q r : ℤ} (e : p+q=r) (a b : Word k K Y Z q) (x : Word k K X Y p) :
    coneWordComp31 k K e (a+b) x = coneWordComp31 k K e a x + coneWordComp31 k K e b x := by
  unfold coneWordComp31
  rw [map_add,LinearMap.add_apply,map_add]

private theorem literalHorn_zeroQJ31 : coneWordComp31 k K em0 Q₀ Jₘ = (0 : Word k K A B (-1)) := by
  rw [coneWordComp31_zeroWords,regrade_refl_word,NativeCone31.targetOut_sourceIn,zeroWord31_zero]

private theorem literalHorn_dQ31 :
    wordD31 k K (A:=C₀) (B:=B) 0 Q₀ = -coneWordComp31 k K e10 F₀ P₁ := by
  rw [zeroWord31_d,NativeCone31.targetOut_delta,zeroWord31_neg,coneWordComp31_zeroWords,regrade_refl_word]

private theorem literalHorn_dJ31 :
    wordD31 k K (A:=A) (B:=C₀) (-1) Jₘ = coneWordComp31 k K e00 I₀ F₀ := by
  rw [zeroWord31_d,NativeCone31.sourceIn_delta,coneWordComp31_zeroWords,regrade_refl_word]

private def literalHornQE31 (hC : K (NativeCone31.cone f hf)) :
    Word k K (NativeCone31.cone f hf) B (-1) :=
  coneWordComp31 k K (A:=NativeCone31.cone f hf) (B:=NativeCone31.cone f hf) (C:=B)
    em0 Q₀ (epsilonWord31 k K (NativeCone31.cone f hf) hC)

def nativeConeLiteralHorn31 (hC : K (NativeCone31.cone f hf)) :
    Word k K A B (-2) :=
  -coneWordComp31 k K (A:=A) (B:=NativeCone31.cone f hf) (C:=B)
    emm (literalHornQE31 k K f hf hC) Jₘ

private theorem literalHorn_dQE31 (hC : K (NativeCone31.cone f hf)) :
    wordD31 k K (A:=C₀) (B:=B) (-1) (literalHornQE31 k K f hf hC) =
      -coneWordComp31 k K em1 (coneWordComp31 k K e10 F₀ P₁) (epsilonWord31 k K (NativeCone31.cone f hf) hC) + Q₀ := by
  have hs : degreeSign k (0:ℤ) = 1 := by simp [degreeSign]
  change wordD31 k K (A:=C₀) (B:=B) (-1)
    (coneWordComp31 k K em0 Q₀ (epsilonWord31 k K (NativeCone31.cone f hf) hC)) = _
  rw [coneWordComp31_d k K em0,literalHorn_dQ31 k K f hf,epsilonWord31_d_identity k K C₀ hC,
    coneWordComp31_neg_left,hs,one_smul,coneWordComp31_id_right]

theorem nativeConeLiteralHorn31_d (hC : K (NativeCone31.cone f hf)) :
    wordD31 k K (A:=A) (B:=B) (-2) (nativeConeLiteralHorn31 k K f hf hC) =
      coneWordComp31 k K em0 F₀ (nativeConePrimitiveA31 k K f hf hC) +
        coneWordComp31 k K e0m (nativeConePrimitiveB31 k K f hf hC) F₀ := by
  have hs : degreeSign k (-1:ℤ) = -1 := by simp [degreeSign]
  change wordD31 k K (A:=A) (B:=B) (-2)
    (-coneWordComp31 k K emm (literalHornQE31 k K f hf hC) Jₘ) = _
  rw [map_neg,coneWordComp31_d k K emm,literalHorn_dQE31 k K f hf hC,
    literalHorn_dJ31 k K f hf,literalHorn_add_left31 k K,coneWordComp31_neg_left,
    literalHorn_zeroQJ31 k K f hf,add_zero,hs,neg_smul,one_smul]
  rw [coneWordComp31_assoc k K e10 em1 em1 e00 F₀ P₁ (epsilonWord31 k K (NativeCone31.cone f hf) hC)]
  rw [coneWordComp31_assoc k K e00 em0 em0 em0 F₀ (coneWordComp31 k K em1 P₁ (epsilonWord31 k K (NativeCone31.cone f hf) hC)) Jₘ]
  rw [← coneWordComp31_assoc k K e0m e0m e00 e0m (literalHornQE31 k K f hf hC) I₀ F₀]
  unfold literalHornQE31
  rw [coneWordComp31_assoc k K em0 e0m e0m em0 Q₀ (epsilonWord31 k K (NativeCone31.cone f hf) hC) I₀]
  change -( -coneWordComp31 k K em0 F₀ (nativeConePrimitiveA31 k K f hf hC) +
      -coneWordComp31 k K e0m (nativeConePrimitiveB31 k K f hf hC) F₀) = _
  abel

#print axioms nativeConeLiteralHorn31
#print axioms nativeConeLiteralHorn31_d
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
