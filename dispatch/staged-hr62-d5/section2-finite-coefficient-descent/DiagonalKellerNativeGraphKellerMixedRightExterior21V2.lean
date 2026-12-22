import HigherReconstruction.DiagonalKellerNativeHochLastView21
import HigherReconstruction.DiagonalKellerNativeHochLastTensorSplit21
import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHomProduct21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21

/-! The right exterior coefficient at the literal last B letter.
Read the cochain before that letter at its actual source b₁, then
compose with the real B arrow on the right. The sign keeps the
entire unsuspended degree of that shorter bar word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)
variable {a₁ : S} {b₁ : T}

def nativeKellerMixedAppendLastB21 (J : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (p : ℤ) :
    NativeGraphKellerIndex21 b₀ a₁ :=
  ⟨J.cutA,J.cutB,J.aPrefix,J.middleDegree,nativeHochShapeAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀))⟩

theorem nativeKellerMixedRightOuterDegree21 (J : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (p q : ℤ) :
    nativeGraphKellerCellOutDegree21 J q+p =
      nativeGraphKellerCellOutDegree21 (nativeKellerMixedAppendLastB21 J b₀ p) (q+1) := by
  change (nativeHochDeg31 J.aPrefix+(J.middleDegree+nativeHochDeg31 J.bSuffix))+q+p =
    (nativeHochDeg31 J.aPrefix+
      (J.middleDegree+nativeHochDeg31 (nativeHochShapeAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)))))+(q+1)
  rw [nativeHochShapeAppend_deg31]
  change (nativeHochDeg31 J.aPrefix+(J.middleDegree+nativeHochDeg31 J.bSuffix))+q+p =
    (nativeHochDeg31 J.aPrefix+(J.middleDegree+(nativeHochDeg31 J.bSuffix+(p-1+0))))+(q+1)
  omega

def nativeKellerMixedLastBSplit21 (J : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T) (p : ℤ) :
    NativeGraphKellerCellInput21 F (nativeKellerMixedAppendLastB21 J b₀ p) ≃ₗ[k]
      (NativeGraphKellerCellInput21 F J ⊗[k] (M.hom b₀ b₁).X p) :=
  let A := nativeHochTensor31 L J.aPrefix
  let P := (M.hom J.cutB (F.obj J.cutA)).X J.middleDegree
  let B := nativeHochTensor31 M J.bSuffix
  let Y := (M.hom b₀ b₁).X p
  (TensorProduct.congr (LinearEquiv.refl k A)
      (TensorProduct.congr (LinearEquiv.refl k P) (nativeHochLastTensorSplit21 M J.bSuffix b₀ p))).trans
    ((TensorProduct.congr (LinearEquiv.refl k A) (TensorProduct.assoc k P B Y).symm).trans
      (TensorProduct.assoc k A (P ⊗[k] B) Y).symm)

theorem nativeKellerMixedLastBSplit_pure21 (J : NativeGraphKellerIndex21 b₁ a₁) {b₀ : T} {p : ℤ}
    (x : nativeHochTensor31 L J.aPrefix) (z : (M.hom J.cutB (F.obj J.cutA)).X J.middleDegree)
    (v : nativeHochTuple31 M J.bSuffix) (y : (M.hom b₀ b₁).X p) :
    nativeKellerMixedLastBSplit21 F J b₀ p
      (x ⊗ₜ[k] (z ⊗ₜ[k]
        nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)))
          (nativeHochTupleAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)) v (y,PUnit.unit)))) =
      (x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) J.bSuffix v)) ⊗ₜ[k] y := by
  let A := nativeHochTensor31 L J.aPrefix
  let P := (M.hom J.cutB (F.obj J.cutA)).X J.middleDegree
  let B := nativeHochTensor31 M J.bSuffix
  let Y := (M.hom b₀ b₁).X p
  let w₀ := nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)))
    (nativeHochTupleAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)) v (y,PUnit.unit))
  let w₁ := nativeHochPureTensor31 (L:=M) J.bSuffix v
  let E := nativeHochLastTensorSplit21 M J.bSuffix b₀ p
  let E₁ := TensorProduct.congr (LinearEquiv.refl k P) E
  let E₂ := TensorProduct.congr (LinearEquiv.refl k A) E₁
  let E₃ := TensorProduct.congr (LinearEquiv.refl k A) (TensorProduct.assoc k P B Y).symm
  let E₄ := (TensorProduct.assoc k A (P ⊗[k] B) Y).symm
  have h₀ : E w₀ = w₁ ⊗ₜ[k] y := nativeHochLastTensorSplit_pure21 M J.bSuffix v y
  have h₁ : E₁ (z ⊗ₜ[k] w₀) = z ⊗ₜ[k] (w₁ ⊗ₜ[k] y) :=
    (TensorProduct.congr_tmul (LinearEquiv.refl k P) E z w₀).trans
      (congrArg (fun t : B ⊗[k] Y => z ⊗ₜ[k] t) h₀)
  have h₂ : E₂ (x ⊗ₜ[k] (z ⊗ₜ[k] w₀)) = x ⊗ₜ[k] (z ⊗ₜ[k] (w₁ ⊗ₜ[k] y)) :=
    (TensorProduct.congr_tmul (LinearEquiv.refl k A) E₁ x (z ⊗ₜ[k] w₀)).trans
      (congrArg (fun t : P ⊗[k] (B ⊗[k] Y) => x ⊗ₜ[k] t) h₁)
  have h₃ : E₃ (x ⊗ₜ[k] (z ⊗ₜ[k] (w₁ ⊗ₜ[k] y))) = x ⊗ₜ[k] ((z ⊗ₜ[k] w₁) ⊗ₜ[k] y) :=
    (TensorProduct.congr_tmul (LinearEquiv.refl k A) (TensorProduct.assoc k P B Y).symm x
      (z ⊗ₜ[k] (w₁ ⊗ₜ[k] y))).trans
        (congrArg (fun t : (P ⊗[k] B) ⊗[k] Y => x ⊗ₜ[k] t)
          (TensorProduct.assoc_symm_tmul z w₁ y))
  calc
    _ = E₄ (E₃ (E₂ (x ⊗ₜ[k] (z ⊗ₜ[k] w₀)))) := rfl
    _ = E₄ (E₃ (x ⊗ₜ[k] (z ⊗ₜ[k] (w₁ ⊗ₜ[k] y)))) :=
      congrArg (fun t : A ⊗[k] (P ⊗[k] (B ⊗[k] Y)) => E₄ (E₃ t)) h₂
    _ = E₄ (x ⊗ₜ[k] ((z ⊗ₜ[k] w₁) ⊗ₜ[k] y)) := congrArg E₄ h₃
    _ = _ := TensorProduct.assoc_symm_tmul x (z ⊗ₜ[k] w₁) y

private def nativeKellerMixedRightOuterUnsigned21 (J : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T)
    (p q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) (nativeKellerMixedAppendLastB21 J b₀ p) :=
  let μ := M.m (a:=b₀) (b:=b₁) (c:=F.obj a₁) (nativeKellerMixedRightOuterDegree21 J b₀ p q)
  (TensorProduct.lift μ).comp ((TensorProduct.map (C b₁ a₁ J) LinearMap.id).comp
    (nativeKellerMixedLastBSplit21 F J b₀ p).toLinearMap)

def nativeKellerMixedRightOuterLast21 (J : NativeGraphKellerIndex21 b₁ a₁) (b₀ : T)
    (p q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) (nativeKellerMixedAppendLastB21 J b₀ p) :=
  twist (q+(nativeHochDeg31 J.aPrefix+(J.middleDegree+nativeHochDeg31 J.bSuffix)))
    (nativeKellerMixedRightOuterUnsigned21 F J b₀ p q C)

theorem nativeKellerMixedRightOuterLast_pure21 (J : NativeGraphKellerIndex21 b₁ a₁)
    {b₀ : T} {p : ℤ} (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (x : nativeHochTensor31 L J.aPrefix) (z : (M.hom J.cutB (F.obj J.cutA)).X J.middleDegree)
    (v : nativeHochTuple31 M J.bSuffix) (y : (M.hom b₀ b₁).X p) :
    nativeKellerMixedRightOuterLast21 F J b₀ p q C
      (x ⊗ₜ[k] (z ⊗ₜ[k]
        nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)))
          (nativeHochTupleAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)) v (y,PUnit.unit)))) =
      nativeKellerMixedRightOuterHomTerm21 F
        (nativeHochDeg31 J.aPrefix+(J.middleDegree+nativeHochDeg31 J.bSuffix)) q
        (nativeKellerMixedRightOuterDegree21 J b₀ p q)
        (C b₁ a₁ J (x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) J.bSuffix v))) y := by
  let U := x ⊗ₜ[k] (z ⊗ₜ[k]
    nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)))
      (nativeHochTupleAppend31 J.bSuffix (.cons (z:=b₁) p (.nil b₀)) v (y,PUnit.unit)))
  have he : nativeKellerMixedRightOuterUnsigned21 F J b₀ p q C U =
      M.m (a:=b₀) (b:=b₁) (c:=F.obj a₁) (nativeKellerMixedRightOuterDegree21 J b₀ p q)
        (C b₁ a₁ J (x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) J.bSuffix v))) y := by
    change (TensorProduct.lift
        (M.m (a:=b₀) (b:=b₁) (c:=F.obj a₁) (nativeKellerMixedRightOuterDegree21 J b₀ p q)))
      (TensorProduct.map (C b₁ a₁ J) LinearMap.id (nativeKellerMixedLastBSplit21 F J b₀ p U)) = _
    rw [show nativeKellerMixedLastBSplit21 F J b₀ p U =
          (x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) J.bSuffix v)) ⊗ₜ[k] y
        from nativeKellerMixedLastBSplit_pure21 F J x z v y,
      TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lift.tmul]
  let d := nativeHochDeg31 J.aPrefix+(J.middleDegree+nativeHochDeg31 J.bSuffix)
  change (twist (q+d) (nativeKellerMixedRightOuterUnsigned21 F J b₀ p q C)) U =
    twist (q+d) (M.m (a:=b₀) (b:=b₁) (c:=F.obj a₁) (nativeKellerMixedRightOuterDegree21 J b₀ p q)
        (C b₁ a₁ J (x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) J.bSuffix v))) y)
  by_cases e : (q+d)%2=0
  · simp only [twist,if_pos e,he]
  · simp only [twist,if_neg e,LinearMap.neg_apply,he]

private def nativeKellerMixedRightOuterFromView21 {a : S} {b₀ b : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b) (m : ℤ)
    (h : NativeHochLastView21 b₀ u) (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) (⟨a,b,v,m,u⟩ : NativeGraphKellerIndex21 b₀ a₁) := by
  cases h with
  | nil => exact 0
  | @last b' dest w p =>
    exact nativeKellerMixedRightOuterLast21 F
      (⟨a,dest,v,m,w⟩ : NativeGraphKellerIndex21 b' a₁) b₀ p q C

def nativeKellerMixedRightOuterD21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerLiteralHomProduct21 F (q+1) := by
  intro b₀ a₁ I
  rcases I with ⟨a,b,v,m,u⟩
  exact nativeKellerMixedRightOuterFromView21 F v u m (nativeHochLastView21 u) q C

#print axioms nativeKellerMixedRightOuterDegree21
#print axioms nativeKellerMixedLastBSplit_pure21
#print axioms nativeKellerMixedRightOuterLast_pure21
#print axioms nativeKellerMixedRightOuterD21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
