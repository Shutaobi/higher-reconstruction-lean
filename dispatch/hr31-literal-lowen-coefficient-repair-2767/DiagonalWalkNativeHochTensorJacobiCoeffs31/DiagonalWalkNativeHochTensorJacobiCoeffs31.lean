import HigherReconstruction.DiagonalWalkNativeHochTensorBraceOperation31
import HigherReconstruction.DiagonalWalkActualTensorMuBase31
import HigherReconstruction.DiagonalWalkNativeLowenRegrade31

/-! Coefficient readback from the *ordinary full tensor product*
Lowen convention. This makes the exact identification needed to
use the published shifted Jacobi law on the original Walk. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p q r s n : ℤ}
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 155000

theorem nativeHochTerms_ofTensor_commOp31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    @Eq (TermsAt L (p+q+1)) (@nativeHochTerms_ofTensor31 k _ S L (p+q+1) (nativeHochTensorCommOp31 F G))
      (@commutator k _ S L p q (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G)) := by
  let f : TermsAt L (p+q+1) := fun w h => nativeHochTensorCommTerms31 F G w h
  have hf : Multilinear f := by
    intro x y z d j n v u h
    exact nativeHochTensorCommTerms_multilinear31 F G v u h
  let E := nativeHochTensorEquiv31 L (p+q+1)
  have H : @Eq (TermsAt L (p+q+1)) (@nativeHochTerms_ofTensor31 k _ S L (p+q+1) (nativeHochTensorCommOp31 F G)) (@f) :=
    congrArg Subtype.val (E.left_inv ⟨f,@hf⟩)
  refine H.trans ?_
  funext x y n w h
  exact nativeHochTensorCommTerms_agrees31 F G w h

theorem nativeHochTerms_ofTensor_mu31 (L : Table.{u,max u v,w} k S) :
    @Eq (TermsAt L (1+1)) (@nativeHochTerms_ofTensor31 k _ S L (1+1) (nativeHochMuTensor31 L))
      (@nativeStructure31 k _ S L) :=
  congrArg Subtype.val ((nativeHochTensorEquiv31 L (1+1)).left_inv
    ⟨nativeStructure31 L,nativeStructure31_multilinear L⟩)

theorem nativeHochTerms_ofTensor_regradeRead31 (e : r=s) (F : NativeHochTensorCochains31 L r)
    (w : Walk L x y) (h : w.deg+s=n) :
    nativeHochTerms_ofTensor31 (e ▸ F) w h=nativeHochTerms_ofTensor31 F w (by omega) := by
  cases e
  rfl

theorem nativeHochTerms_ofTensor_addRead31 (F G : NativeHochTensorCochains31 L r)
    (w : Walk L x y) (h : w.deg+r=n) :
    nativeHochTerms_ofTensor31 (F+G) w h=nativeHochTerms_ofTensor31 F w h+nativeHochTerms_ofTensor31 G w h := by
  let t := nativeHochShapeOf31 w
  let a := nativeHochPureTensor31 t (nativeHochValues31 w)
  let A := F x y t a
  let B := G x y t a
  let e : nativeHochDeg31 t+r=n := (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h
  let T := rawDiffTransportLM31 (L.hom x y) e
  change (e ▸ (A+B))=(e ▸ A)+(e ▸ B)
  calc
    _ = T (A+B) := (rawDiffTransportLM31_apply (L.hom x y) e _).symm
    _ = T A+T B := map_add T A B
    _ = _ := congrArg₂ (·+·) (rawDiffTransportLM31_apply (L.hom x y) e A)
      (rawDiffTransportLM31_apply (L.hom x y) e B)

theorem nativeHochTerms_ofTensor_twistRead31 (j : ℤ) (F : NativeHochTensorCochains31 L r)
    (w : Walk L x y) (h : w.deg+r=n) :
    nativeHochTerms_ofTensor31 (twist j F) w h=twist j (nativeHochTerms_ofTensor31 F w h) := by
  by_cases hj : j%2=0
  · simp only [twist,if_pos hj]
  · simp only [twist,if_neg hj]
    let t := nativeHochShapeOf31 w
    let A := F x y t (nativeHochPureTensor31 t (nativeHochValues31 w))
    let e : nativeHochDeg31 t+r=n := (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h
    let T := rawDiffTransportLM31 (L.hom x y) e
    change (e ▸ (-A))= -(e ▸ A)
    calc
      _ = T (-A) := (rawDiffTransportLM31_apply (L.hom x y) e _).symm
      _ = -T A := map_neg T A
      _ = _ := congrArg Neg.neg (rawDiffTransportLM31_apply (L.hom x y) e A)

#print axioms nativeHochTerms_ofTensor_commOp31
#print axioms nativeHochTerms_ofTensor_mu31
#print axioms nativeHochTerms_ofTensor_regradeRead31
#print axioms nativeHochTerms_ofTensor_addRead31
#print axioms nativeHochTerms_ofTensor_twistRead31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
