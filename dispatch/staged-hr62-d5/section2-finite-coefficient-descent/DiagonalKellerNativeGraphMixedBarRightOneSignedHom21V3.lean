import HigherReconstruction.DiagonalKellerNativeGraphMixedBarRightOneFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroCochainEval21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamCollapse21

/-! On the literal (0,1) cell with both exterior identities, compare
the raw signed boundary to Keller's original exterior and P_F/B seam.
The suspension conversion on this input is -twist m (m=degree of P_F).
This is the horizontal coefficient only, not an all-word chain map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) {a : S} {b₀ b₁ : T} {m p : ℤ}

theorem nativeKellerMixedBarRightOneEvalDegree21 (m p q : ℤ) : (m+q)+p=(m+p)+q := by
  omega

theorem nativeKellerMixedBarRightOneOuter_eval21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (z : (M.hom b₁ (F.obj a)).X m) (y : (M.hom b₀ b₁).X p) :
    nativeKellerMixedBarZeroCochainEval21 F a b₀ q C (m+p)
      (nativeKellerMixedBarRightOneOuterFace21 F a b₀
        (nativeKellerMixedBarZeroUnitIndex21 a b₀ m) b₁ p (L.id a) z y (M.id b₀)) =
      times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a)
        (nativeKellerMixedBarRightOneEvalDegree21 m p q)
        (nativeKellerMixedBarZeroCap21 F a b₁ q C m z) y := by
  unfold nativeKellerMixedBarRightOneOuterFace21
  rw [nativeKellerMixedBarZeroCochainEval_pure21]
  let N := (m+p)+q
  let c := nativeKellerMixedBarZeroCap21 F a b₁ q C m z
  let j := ((nativeKellerMixedBarZeroUnitIndex21 a b₀ m).rightOneOuter b₁ p).raiseCochainDegree q
  let v := times F (A:=Sum.inr b₀) (B:=Sum.inr b₀) (C:=Sum.inr b₁) (rfl : p+0=p+0) y (M.id b₀)
  change twist (q*0)
    (nativeKellerMixedBarZeroAug21 F a b₀ N (nativeKellerMixedBarZeroPure21 F a b₀ N j (L.id a) c v)) = _
  rw [mul_zero]
  simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
  rw [nativeKellerMixedBarZeroAug_pure21]
  let e := nativeKellerMixedBarRightOneEvalDegree21 m p q
  let w := times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a) e c y
  have hAssoc := Table.Graph.assoc F
    (A:=Sum.inr b₀) (B:=Sum.inr b₀) (C:=Sum.inr b₁) (D:=Sum.inl a) e (add_zero N) c y (M.id b₀)
  have hR : times F (A:=Sum.inr b₀) (B:=Sum.inr b₀) (C:=Sum.inl a) (add_zero N) w (M.id b₀)=w :=
    (Table.Graph.unit F (s:=Sum.inr b₀) (t:=Sum.inl a) w).2
  have hInner : times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a) j.inner_eq c v=w :=
    hAssoc.symm.trans hR
  have hL : times F (A:=Sum.inr b₀) (B:=Sum.inl a) (C:=Sum.inl a) j.outer_eq (L.id a) w=w :=
    (Table.Graph.unit F (s:=Sum.inr b₀) (t:=Sum.inl a) w).1
  exact (congrArg (times F (A:=Sum.inr b₀) (B:=Sum.inl a) (C:=Sum.inl a) j.outer_eq (L.id a)) hInner).trans hL

theorem nativeKellerMixedBarRightOneSeam_eval21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (z : (M.hom b₁ (F.obj a)).X m) (y : (M.hom b₀ b₁).X p) :
    nativeKellerMixedBarZeroCochainEval21 F a b₀ q C (m+p)
      (nativeKellerMixedBarRightOneSeamFace21 F a b₀
        (nativeKellerMixedBarZeroUnitIndex21 a b₀ m) b₁ p (L.id a) z y (M.id b₀)) =
      nativeKellerMixedBarZeroCap21 F a b₀ q C (m+p)
        (times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a) (rfl : m+p=m+p) z y) := by
  let t := times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a) (rfl : m+p=m+p) z y
  change nativeKellerMixedBarZeroCochainEval21 F a b₀ q C (m+p)
    (nativeKellerMixedBarZeroSection21 F a b₀ (m+p) t) = _
  exact nativeKellerMixedBarZeroCochainEval_section21 F a b₀ q C (m+p) t

private theorem nativeKellerMixedBarRightOneEval_phase21 {V : Type h} [AddCommGroup V]
    (q m : ℤ) (u v : V) :
    -twist q (-twist m (u-v)) = twist (q+m) u + -twist q (twist m v) := by
  rw [DiagonalRight.twist_sum]
  by_cases hq : q%2=0
  · by_cases hm : m%2=0
    · simp only [twist,if_pos hq,if_pos hm]
      abel
    · simp only [twist,if_pos hq,if_neg hm]
      abel
  · by_cases hm : m%2=0
    · simp only [twist,if_neg hq,if_pos hm]
      abel
    · simp only [twist,if_neg hq,if_neg hm]
      abel

theorem nativeKellerMixedBarRightOneSignedHom_compare21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q)
    (z : (M.hom b₁ (F.obj a)).X m) (y : (M.hom b₀ b₁).X p) :
    -twist q (nativeKellerMixedBarZeroCochainEval21 F a b₀ q C (m+p)
      (-twist m (nativeKellerMixedBarRightOneBoundary21 F a b₀
        (nativeKellerMixedBarZeroUnitIndex21 a b₀ m) b₁ p (L.id a) z y (M.id b₀)))) =
      nativeKellerMixedRightOuterHomTerm21 F m q (nativeKellerMixedBarRightOneEvalDegree21 m p q)
        (nativeKellerMixedBarZeroCap21 F a b₁ q C m z) y +
      nativeKellerMixedRightHomTerm21 F 0 q (nativeKellerMixedBarZeroCap21 F a b₀ q C (m+p)) z y := by
  let E := nativeKellerMixedBarZeroCochainEval21 F a b₀ q C (m+p)
  let c := nativeKellerMixedBarZeroCap21 F a b₀ q C (m+p)
  let i := nativeKellerMixedBarZeroUnitIndex21 a b₀ m
  let u := nativeKellerMixedBarRightOneOuterFace21 F a b₀ i b₁ p (L.id a) z y (M.id b₀)
  let v := nativeKellerMixedBarRightOneSeamFace21 F a b₀ i b₁ p (L.id a) z y (M.id b₀)
  let t : (M.hom b₀ (F.obj a)).X (m+p) := M.m (a:=b₀) (b:=b₁) (c:=F.obj a)
    (rfl : m+p=m+p) z y
  let w : (M.hom b₀ (F.obj a)).X ((m+p)+q) := M.m (a:=b₀) (b:=b₁) (c:=F.obj a)
    (nativeKellerMixedBarRightOneEvalDegree21 m p q) (nativeKellerMixedBarZeroCap21 F a b₁ q C m z) y
  have hu : E u=w := nativeKellerMixedBarRightOneOuter_eval21 F q C z y
  have hv : E v=c t := nativeKellerMixedBarRightOneSeam_eval21 F q C z y
  have he : E (-twist m (u-v)) = -twist m (w-c t) := by
    rw [map_neg,twist_map E,map_sub,hu,hv]
  have hc : nativeKellerMixedRightHomTerm21 F 0 q c z y = -twist q (twist m (c t)) := by
    unfold nativeKellerMixedRightHomTerm21
    have h0 (x : (M.hom b₀ (F.obj a)).X (m+p)) : twist 0 x=x :=
      if_pos (show (0 : ℤ)%2=0 by decide)
    have hAct : nativeKellerMixedRightAction21 F (a:=a) (b₁:=b₀) (b₂:=b₁) m p (z ⊗ₜ[k] y)=twist m t :=
      nativeKellerMixedRightAction_tmul21 F z y
    rw [h0,hAct,twist_map c]
  change -twist q (E (-twist m (u-v))) = twist (q+m) w + nativeKellerMixedRightHomTerm21 F 0 q c z y
  exact (congrArg (fun x => -twist q x) he).trans
    ((nativeKellerMixedBarRightOneEval_phase21 q m w (c t)).trans
      (congrArg (fun x : (M.hom b₀ (F.obj a)).X ((m+p)+q) => twist (q+m) w+x) hc.symm))

#print axioms nativeKellerMixedBarRightOneEvalDegree21
#print axioms nativeKellerMixedBarRightOneOuter_eval21
#print axioms nativeKellerMixedBarRightOneSeam_eval21
#print axioms nativeKellerMixedBarRightOneSignedHom_compare21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
