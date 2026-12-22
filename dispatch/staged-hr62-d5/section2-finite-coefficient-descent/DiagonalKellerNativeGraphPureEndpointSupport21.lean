import HigherReconstruction.DiagonalKellerNativeGraphEndpointSplit21
import HigherReconstruction.DiagonalKellerLiteralGraphPureLeftPrefix21
import HigherReconstruction.DiagonalKellerLiteralGraphPureRightScan21
import HigherReconstruction.DiagonalWalkActualTensorCochain31

/-! The actual pure endpoint zero extensions satisfy the hypotheses
used in the two original connecting face computations. Their raw
terms are the inverse of the existing native tensor equivalence,
not newly chosen multilinear representatives. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem literalGraphRaw_ofTensor_zeroAt21 {r n : ℤ} {x y : S ⊕ T}
    (R : NativeHochTensorCochains31 (glue F) r)
    (hR : ∀ s : NativeHochShape31 (S ⊕ T) x y, R x y s=0)
    (w : Walk (glue F) x y) (h : w.deg+r=n) :
    rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val w h = 0 := by
  let E := nativeHochActualTensorLinear31 (glue F) r
  let f := E.symm R
  let s := nativeHochShapeOf31 w
  let a := nativeHochValues31 w
  have hEq : E f = R := E.apply_symm_apply R
  have h0 : rawCoeff31 f.val (nativeHochFill31 (glue F) s a)
      (n:=nativeHochDeg31 s+r) (by rw [nativeHochFill_deg31]) = 0 := by
    calc
      _ = E f x y s (nativeHochPureTensor31 s a) :=
        (nativeHochActualTensor_read31 r f s a).symm
      _ = R x y s (nativeHochPureTensor31 s a) :=
        congrArg
          (fun U : NativeHochTensorCochains31 (glue F) r => U x y s (nativeHochPureTensor31 s a)) hEq
      _ = 0 := LinearMap.congr_fun (hR s) (nativeHochPureTensor31 s a)
  have e : nativeHochDeg31 s+r=n := (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h
  cases e
  exact (term_congr (rawCoeff31 f.val) (nativeHochFill_values31 w).symm).trans h0

def nativeGraphLeftExtension21 {r : ℤ} (A : NativeGraphLeftCoeffs21 F r) :
    NativeHochTensorCochains31 (glue F) r :=
  (nativeGraphEndpointSplit21 F r).symm (A,(0,0))

def nativeGraphRightExtension21 {r : ℤ} (B : NativeGraphRightCoeffs21 F r) :
    NativeHochTensorCochains31 (glue F) r :=
  (nativeGraphEndpointSplit21 F r).symm (0,(B,0))

theorem nativeGraphLeftExtension_startsRightZero21 {r : ℤ} (A : NativeGraphLeftCoeffs21 F r) :
    LiteralGraphStartsRightZero21 F
      (rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm (nativeGraphLeftExtension21 F A)).val) := by
  intro b z n w h
  exact literalGraphRaw_ofTensor_zeroAt21 F (nativeGraphLeftExtension21 F A)
    (fun s => by cases z <;> rfl) w h

theorem nativeGraphRightExtension_endsLeftZero21 {r : ℤ} (B : NativeGraphRightCoeffs21 F r) :
    LiteralGraphEndsLeftZero21 F
      (rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm (nativeGraphRightExtension21 F B)).val) := by
  intro x a n w h
  exact literalGraphRaw_ofTensor_zeroAt21 F (nativeGraphRightExtension21 F B)
    (fun s => by cases x <;> rfl) w h

#print axioms literalGraphRaw_ofTensor_zeroAt21
#print axioms nativeGraphLeftExtension_startsRightZero21
#print axioms nativeGraphRightExtension_endsLeftZero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
