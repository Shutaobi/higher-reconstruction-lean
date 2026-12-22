import HigherReconstruction.DiagonalWalkActualTensorH31
import HigherReconstruction.DiagonalWalkNativeHochTensorBraceOperation31
import HigherReconstruction.DiagonalWalkActualBracketRestriction31

/-! The Gerstenhaber operation on the actual tensor cohomology is
the same original commutator before quotient, with actual closed
representatives and not an independently chosen class operation. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {r : ℤ}
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 159000

theorem nativeHochActualTensorCycle_terms31 (c : Cycle L r) :
    @Eq (TermsAt L r)
      (@nativeHochTerms_ofTensor31 k _ S L r (nativeHochActualTensorLinear31 L r (actualWalkCycle31 c).val))
      (@c.terms) := by
  let E := nativeHochTensorEquiv31 L r
  let a : {f : TermsAt L r // Multilinear f} := ⟨rawCoeff31 (actualWalkCycle31 c).val.val,(actualWalkCycle31 c).val.property⟩
  have h₀ : @Eq (TermsAt L r) (@nativeHochTerms_ofTensor31 k _ S L r (E a)) (@a.val) :=
    congrArg Subtype.val (E.left_inv a)
  exact h₀.trans (rawCoeff_rawOfTerms31 c.terms)

def nativeHochActualTensorBracket31 (P : ActualWalkBracket31 L) (p q : ℤ)
    (x : H (nativeHochActualTensorCochain31 L) (p+1)) (y : H (nativeHochActualTensorCochain31 L) (q+1)) :
    H (nativeHochActualTensorCochain31 L) (p+q+1) :=
  nativeHochActualTensorH31 L (p+q+1)
    (P.run p q ((nativeHochActualTensorH31 L (p+1)).symm x) ((nativeHochActualTensorH31 L (q+1)).symm y))

theorem nativeHochActualTensorBracket_rep31 (P : ActualWalkBracket31 L) (p q : ℤ)
    (c : Cycle L (p+1)) (d : Cycle L (q+1)) :
    ∃ e : cycles (nativeHochActualTensorCochain31 L) (p+q+1),
      e.val = nativeHochTensorCommOp31 (nativeHochActualTensorLinear31 L (p+1) (actualWalkCycle31 c).val)
        (nativeHochActualTensorLinear31 L (q+1) (actualWalkCycle31 d).val) ∧
      cls (nativeHochActualTensorCochain31 L) (p+q+1) e =
        nativeHochActualTensorBracket31 P p q
          (nativeHochActualTensorH31 L (p+1) (actualWalkClass31 c))
          (nativeHochActualTensorH31 L (q+1) (actualWalkClass31 d)) := by
  obtain ⟨e,he,hclass⟩ := P.rep p q c d
  let E := onCycles (nativeHochActualTensorChain31 L) (p+q+1) (actualWalkCycle31 e)
  let F := nativeHochActualTensorLinear31 L (p+1) (actualWalkCycle31 c).val
  let G := nativeHochActualTensorLinear31 L (q+1) (actualWalkCycle31 d).val
  refine ⟨E,?_,?_⟩
  · funext x y s
    apply nativeHochTensor_ext31 s
    intro a
    let w := nativeHochFill31 L s a
    have h : w.deg+(p+q+1)=nativeHochDeg31 s+(p+q+1) := by rw [nativeHochFill_deg31]
    have hF := nativeHochActualTensorCycle_terms31 c
    have hG := nativeHochActualTensorCycle_terms31 d
    calc
      _ = e.terms w h := nativeHochActualTensorCycle_read31 e s a
      _ = commutator c.terms d.terms w h := he w h
      _ = commutator (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) w h := by
        dsimp only [F,G]
        rw [hF,hG]
      _ = _ := (nativeHochTensorCommOp_read31 F G s a).symm
  · exact (nativeHochActualTensorH_class31 e).symm.trans (by
      unfold nativeHochActualTensorBracket31
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,hclass])

#print axioms nativeHochActualTensorCycle_terms31
#print axioms nativeHochActualTensorBracket_rep31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
