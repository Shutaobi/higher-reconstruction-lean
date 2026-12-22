import HigherReconstruction.DiagonalKellerNativeGraphEndpointSplit21
import HigherReconstruction.DiagonalWalkActualTensorCochain31

/-! The literal mixed zero extension has zero original raw reads at
the two pure endpoint colors. This is a pointwise evaluation on the
same native representative; it does not use block-closure under d. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerZeroReadTransport21 (Y : Cochain.{u,h} k) {i j : ℤ} (e : i=j) :
    Eq.ndrec (motive:=Y.X) (0 : Y.X i) e = 0 := by
  cases e
  rfl

private theorem nativeKellerRawReadTransport21 {x y : S ⊕ T} {r i j : ℤ}
    (f : TermsAt (glue F) r) (W : Walk (glue F) x y) (h : W.deg+r=i) (e : i=j) :
    Eq.ndrec (motive:=((glue F).hom x y).X) (f W h) e = f W (h.trans e) := by
  cases e
  rfl

theorem nativeKellerRawTensorZeroEndpoint21 {r n : ℤ} {x y : S ⊕ T}
    (R : NativeHochTensorCochains31 (glue F) r)
    (hR : ∀ s : NativeHochShape31 (S ⊕ T) x y, R x y s = 0)
    (W : Walk (glue F) x y) (h : W.deg+r=n) :
    rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val W h = 0 := by
  let E := nativeHochActualTensorLinear31 (glue F) r
  let f := E.symm R
  let g : TermsAt (glue F) r := rawCoeff31 f.val
  let s := nativeHochShapeOf31 W
  let a := nativeHochValues31 W
  let P := nativeHochPureTensor31 (L:=glue F) s a
  let h₀ : W.deg+r=nativeHochDeg31 s+r := congrArg (·+r) (nativeHochShapeOf_deg31 W).symm
  let e : nativeHochDeg31 s+r=n := h₀.symm.trans h
  have hE : E f = R := E.apply_symm_apply R
  have hz : g W h₀ = 0 := by
    calc
      _ = g (nativeHochFill31 (glue F) s a) (by rw [nativeHochFill_deg31]) :=
        term_congr g (nativeHochFill_values31 W).symm
      _ = E f x y s P := (nativeHochActualTensor_read31 r f s a).symm
      _ = R x y s P := congrArg (fun U : NativeHochTensorCochains31 (glue F) r => U x y s P) hE
      _ = _ := by
        simpa only [LinearMap.zero_apply] using LinearMap.congr_fun (hR s) P
  exact (nativeKellerRawReadTransport21 F g W h₀ e).symm.trans
    ((congrArg (fun Z => Eq.ndrec (motive:=((glue F).hom x y).X) Z e) hz).trans
      (nativeKellerZeroReadTransport21 ((glue F).hom x y) e))

theorem nativeKellerMixedZeroExtension_leftRaw_zero21 {a a₁ : S} {r n : ℤ}
    (C : NativeGraphMixedCoeffs21 F r) (v : Walk L a a₁) (h : (v.map (left F)).deg+r=n) :
    let R := (nativeGraphEndpointSplit21 F r).symm (0,(0,C))
    rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val (v.map (left F)) h = 0 := by
  intro R
  exact nativeKellerRawTensorZeroEndpoint21 F R (fun _ => rfl) (v.map (left F)) h

theorem nativeKellerMixedZeroExtension_rightRaw_zero21 {b₀ b : T} {r n : ℤ}
    (C : NativeGraphMixedCoeffs21 F r) (u : Walk M b₀ b) (h : (u.map (right F)).deg+r=n) :
    let R := (nativeGraphEndpointSplit21 F r).symm (0,(0,C))
    rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val (u.map (right F)) h = 0 := by
  intro R
  exact nativeKellerRawTensorZeroEndpoint21 F R (fun _ => rfl) (u.map (right F)) h

#print axioms nativeKellerRawTensorZeroEndpoint21
#print axioms nativeKellerMixedZeroExtension_leftRaw_zero21
#print axioms nativeKellerMixedZeroExtension_rightRaw_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
