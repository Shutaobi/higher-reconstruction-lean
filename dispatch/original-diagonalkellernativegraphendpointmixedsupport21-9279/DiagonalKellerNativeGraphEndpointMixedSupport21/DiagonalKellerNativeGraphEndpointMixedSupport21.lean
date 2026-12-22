import HigherReconstruction.DiagonalKellerNativeGraphEndpointSplit21
import HigherReconstruction.DiagonalKellerLiteralGraphMixedOnlyDiff21
import HigherReconstruction.DiagonalWalkActualTensorDFaces31

/-! Actual block triangularity for the graph's native differential:
its original right-to-left product block has no outgoing differential
into either same-color block. Evaluation uses all original pure
tensors and does not assume a derived endomorphism comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeGraphEndpointMixedExtension_zero21 {r : ℤ} (C : NativeGraphMixedCoeffs21 F r)
    {x y : S ⊕ T} (e : graphNonMixedEndpoints21 x y)
    (s : NativeHochShape31 (S ⊕ T) x y) :
    (nativeGraphEndpointSplit21 F r).symm (0,(0,C)) x y s = 0 := by
  cases x with
  | inl a => cases y <;> rfl
  | inr b =>
    cases y with
    | inl a => exact False.elim e
    | inr b' => rfl

theorem literalGraphMixedOnly_ofTensorZero21 {r : ℤ}
    (R : NativeHochTensorCochains31 (glue F) r)
    (hR : ∀ {x y : S ⊕ T}, graphNonMixedEndpoints21 x y →
      ∀ s : NativeHochShape31 (S ⊕ T) x y, R x y s = 0) :
    LiteralGraphMixedOnly21 F (rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val) := by
  have hRaw : @Eq (TermsAt (glue F) r)
      (rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val)
      (nativeHochTerms_ofTensor31 R) := by
    change @Eq (TermsAt (glue F) r) (rawCoeff31 (rawOfTerms31 (nativeHochTerms_ofTensor31 R))) _
    exact rawCoeff_rawOfTerms31 _
  rw [hRaw]
  intro x y n hxy w h
  let s := nativeHochShapeOf31 w
  let a := nativeHochValues31 w
  let e : nativeHochDeg31 s+r=n := (congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h
  let E (i : ℤ) := ((glue F).hom x y).X i
  have hz {i j : ℤ} (d : i=j) : Eq.ndrec (motive:=E) (0 : E i) d = 0 := by
    cases d
    rfl
  change Eq.ndrec (motive:=E) (R x y s (nativeHochPureTensor31 s a)) e = 0
  exact (congrArg (fun c : E (nativeHochDeg31 s+r) => Eq.ndrec (motive:=E) c e)
    (LinearMap.congr_fun (hR hxy s) (nativeHochPureTensor31 s a))).trans (hz e)

theorem nativeGraphEndpointMixedExtension_d_zero21 {r : ℤ} (C : NativeGraphMixedCoeffs21 F r)
    {x y : S ⊕ T} (e : graphNonMixedEndpoints21 x y)
    (s : NativeHochShape31 (S ⊕ T) x y) :
    ((nativeHochActualTensorCochain31 (glue F)).d r
      ((nativeGraphEndpointSplit21 F r).symm (0,(0,C)))) x y s = 0 := by
  let R := (nativeGraphEndpointSplit21 F r).symm (0,(0,C))
  let E := nativeHochActualTensorLinear31 (glue F) r
  let f := E.symm R
  change ((nativeHochActualTensorCochain31 (glue F)).d r R) x y s = 0
  have hf : LiteralGraphMixedOnly21 F (rawCoeff31 f.val) :=
    literalGraphMixedOnly_ofTensorZero21 F R (fun hxy z => nativeGraphEndpointMixedExtension_zero21 F C hxy z)
  have hER : E f = R := E.apply_symm_apply R
  rw [← hER]
  apply nativeHochTensor_ext31 s
  intro a
  exact (nativeHochActualTensorD_raw31 f s a rfl).trans
    (literalGraphMixedOnly_rawDiff21 F f.val hf e (nativeHochFill31 (glue F) s a) _)

#print axioms nativeGraphEndpointMixedExtension_zero21
#print axioms literalGraphMixedOnly_ofTensorZero21
#print axioms nativeGraphEndpointMixedExtension_d_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
