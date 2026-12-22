import HigherReconstruction.DiagonalKellerNativeGraphMixedBarLeftOneFaces21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroCochainEval21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamCollapse21

/-! The horizontal coefficient of the literal (1,0) cell with
both exterior identities. The exterior face puts the A letter
outside the cochain, giving twist(q*p); the seam remains inside.
No additional input phase or right-side comparison is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) {a₀ a : S} {b : T} {m p : ℤ}

theorem nativeKellerMixedBarLeftOneEvalDegree21 (m p q : ℤ) : p+(m+q)=(m+p)+q := by
  omega

private theorem nativeKellerMixedBarLeftOneTimes_cast21 {A B D : S ⊕ T} {i j n n' : ℤ}
    (e : i+j=n) (h : n=n') (x : (edge F B D).X i) (y : (edge F A B).X j) :
    Eq.ndrec (motive:=(edge F A D).X) (times F (A:=A) (B:=B) (C:=D) e x y) h =
      times F (A:=A) (B:=B) (C:=D) (e.trans h) x y := by
  cases h
  rfl

theorem nativeKellerMixedBarLeftOneOuter_eval21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (uA : (L.hom a₀ a).X p) (z : (M.hom b (F.obj a₀)).X m) :
    nativeKellerMixedBarZeroCochainEval21 F a b q C (m+p)
      (nativeKellerMixedBarLeftOneOuterFace21 F a b
        (nativeKellerMixedBarZeroUnitIndex21 a b m) a₀ p (L.id a) uA z (M.id b)) =
      twist (q*p) (times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a)
        (nativeKellerMixedBarLeftOneEvalDegree21 m p q)
        uA (nativeKellerMixedBarZeroCap21 F a₀ b q C m z)) := by
  unfold nativeKellerMixedBarLeftOneOuterFace21
  rw [nativeKellerMixedBarZeroCochainEval_pure21]
  let N := (m+p)+q
  let c := nativeKellerMixedBarZeroCap21 F a₀ b q C m z
  let j := ((nativeKellerMixedBarZeroUnitIndex21 a b m).leftOneOuter a₀ p).raiseCochainDegree q
  let u₀ := times F (A:=Sum.inl a₀) (B:=Sum.inl a) (C:=Sum.inl a) (rfl : 0+p=0+p) (L.id a) uA
  change twist (q*(0+p)) (nativeKellerMixedBarZeroAug21 F a b N
    (nativeKellerMixedBarZeroPure21 F a b N j u₀ c (M.id b))) = _
  rw [nativeKellerMixedBarZeroAug_pure21]
  have hR : times F (A:=Sum.inr b) (B:=Sum.inr b) (C:=Sum.inl a₀) j.inner_eq c (M.id b)=c :=
    (Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inl a₀) c).2
  let f := times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) j.outer_eq u₀
  let e := nativeKellerMixedBarLeftOneEvalDegree21 m p q
  let w := times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) e uA c
  let s := p+(m+q)
  let h₀ : (0+p)+(m+q)=s := congrArg (fun t : ℤ => t+(m+q)) (zero_add p)
  let w₀ := times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) (rfl : p+(m+q)=s) uA c
  have hAssoc := Table.Graph.assoc F
    (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) (D:=Sum.inl a) (rfl : 0+p=0+p) h₀ (L.id a) uA c
  have hL : times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl a) (zero_add s) (L.id a) w₀=w₀ :=
    (Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inl a) w₀).1
  have hUncast : times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) h₀ u₀ c=w₀ := hAssoc.trans hL
  have hOuter : f c = w := by
    calc
      _ = Eq.ndrec (motive:=(M.hom b (F.obj a)).X)
          (times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) h₀ u₀ c) e :=
        (nativeKellerMixedBarLeftOneTimes_cast21 F (A:=Sum.inr b) (B:=Sum.inl a₀) (D:=Sum.inl a)
          h₀ e u₀ c).symm
      _ = Eq.ndrec (motive:=(M.hom b (F.obj a)).X) w₀ e :=
        congrArg (fun z' : (M.hom b (F.obj a)).X s => Eq.ndrec (motive:=(M.hom b (F.obj a)).X) z' e) hUncast
      _ = _ := nativeKellerMixedBarLeftOneTimes_cast21 F (A:=Sum.inr b) (B:=Sum.inl a₀) (D:=Sum.inl a)
        (rfl : p+(m+q)=s) e uA c
  calc
    _ = twist (q*(0+p)) (f c) := congrArg (fun x => twist (q*(0+p)) (f x)) hR
    _ = twist (q*p) (f c) := congrArg (fun r : ℤ => twist (q*r) (f c)) (zero_add p)
    _ = _ := congrArg (twist (q*p)) hOuter

theorem nativeKellerMixedBarLeftOneSeam_eval21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (uA : (L.hom a₀ a).X p) (z : (M.hom b (F.obj a₀)).X m) :
    nativeKellerMixedBarZeroCochainEval21 F a b q C (m+p)
      (nativeKellerMixedBarLeftOneSeamFace21 F a b
        (nativeKellerMixedBarZeroUnitIndex21 a b m) a₀ p (L.id a) uA z (M.id b)) =
      Eq.ndrec (motive:=(M.hom b (F.obj a)).X)
        (nativeKellerMixedBarZeroCap21 F a b q C (p+m)
          (times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) (rfl : p+m=p+m) uA z))
        (congrArg (fun r : ℤ => r+q) (add_comm p m)) := by
  let t := times F (A:=Sum.inr b) (B:=Sum.inl a₀) (C:=Sum.inl a) (rfl : p+m=p+m) uA z
  have h (n : ℤ) (e : p+m=n) :
      nativeKellerMixedBarZeroCochainEval21 F a b q C n
        (nativeKellerMixedBarZeroPure21 F a b n
          ⟨a,b,0,p+m,0,p+m,add_zero (p+m),(zero_add (p+m)).trans e⟩ (L.id a) t (M.id b)) =
        Eq.ndrec (motive:=(M.hom b (F.obj a)).X)
          (nativeKellerMixedBarZeroCap21 F a b q C (p+m) t) (congrArg (fun r : ℤ => r+q) e) := by
    cases e
    exact nativeKellerMixedBarZeroCochainEval_section21 F a b q C (p+m) t
  exact h (m+p) (add_comm p m)

private theorem nativeKellerMixedBarLeftOneEval_phase21 {V : Type h} [AddCommGroup V]
    (q r : ℤ) (u v : V) :
    -twist q (twist r u-v) = -twist (q+r) u + -twist q (-v) := by
  rw [DiagonalRight.twist_sum]
  let x := twist r u
  change -twist q (x-v) = -twist q x + -twist q (-v)
  by_cases hq : q%2=0
  · simp only [twist,if_pos hq]
    abel
  · simp only [twist,if_neg hq]
    abel

theorem nativeKellerMixedBarLeftOneSignedHom_compare21 (q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q)
    (uA : (L.hom a₀ a).X p) (z : (M.hom b (F.obj a₀)).X m) :
    -twist q (nativeKellerMixedBarZeroCochainEval21 F a b q C (m+p)
      (nativeKellerMixedBarLeftOneBoundary21 F a b
        (nativeKellerMixedBarZeroUnitIndex21 a b m) a₀ p (L.id a) uA z (M.id b))) =
      nativeKellerMixedLeftOuterHomTerm21 F q (nativeKellerMixedBarLeftOneEvalDegree21 m p q)
        uA (nativeKellerMixedBarZeroCap21 F a₀ b q C m z) +
      nativeKellerMixedLeftHomTerm21 F 0 q
        (Eq.ndrec (motive:=fun n => (M.hom b (F.obj a)).X (p+m) →ₗ[k] (M.hom b (F.obj a)).X n)
          (nativeKellerMixedBarZeroCap21 F a b q C (p+m)) (congrArg (fun r : ℤ => r+q) (add_comm p m)))
        uA z := by
  let E := nativeKellerMixedBarZeroCochainEval21 F a b q C (m+p)
  let D := M.hom b (F.obj a)
  let h := congrArg (fun r : ℤ => r+q) (add_comm p m)
  let c : D.X (p+m) →ₗ[k] D.X ((m+p)+q) :=
    Eq.ndrec (motive:=fun n => D.X (p+m) →ₗ[k] D.X n) (nativeKellerMixedBarZeroCap21 F a b q C (p+m)) h
  let i := nativeKellerMixedBarZeroUnitIndex21 a b m
  let u := nativeKellerMixedBarLeftOneOuterFace21 F a b i a₀ p (L.id a) uA z (M.id b)
  let v := nativeKellerMixedBarLeftOneSeamFace21 F a b i a₀ p (L.id a) uA z (M.id b)
  let t : D.X (p+m) := M.m (a:=b) (b:=F.obj a₀) (c:=F.obj a)
    (rfl : p+m=p+m) (F.push a₀ a p uA) z
  let w : D.X ((m+p)+q) := M.m (a:=b) (b:=F.obj a₀) (c:=F.obj a)
    (nativeKellerMixedBarLeftOneEvalDegree21 m p q)
    (F.push a₀ a p uA) (nativeKellerMixedBarZeroCap21 F a₀ b q C m z)
  have hApply (n : ℤ) (e : (p+m)+q=n) :
      (Eq.ndrec (motive:=fun d => D.X (p+m) →ₗ[k] D.X d)
        (nativeKellerMixedBarZeroCap21 F a b q C (p+m)) e) t =
        Eq.ndrec (motive:=D.X) (nativeKellerMixedBarZeroCap21 F a b q C (p+m) t) e := by
    cases e
    rfl
  have hu : E u=twist (q*p) w := nativeKellerMixedBarLeftOneOuter_eval21 F q C uA z
  have hv : E v=c t := (nativeKellerMixedBarLeftOneSeam_eval21 F q C uA z).trans (hApply _ h).symm
  have he : E (u-v) = twist (q*p) w-c t :=
    (map_sub E u v).trans (congrArg₂ (fun x y : D.X ((m+p)+q) => x-y) hu hv)
  have hc : nativeKellerMixedLeftHomTerm21 F 0 q c uA z = -twist q (-(c t)) := by
    unfold nativeKellerMixedLeftHomTerm21
    have h0 (x : (M.hom b (F.obj a)).X (p+m)) : twist 0 x=x :=
      if_pos (show (0 : ℤ)%2=0 by decide)
    have hAct : nativeKellerMixedLeftAction21 F (a₀:=a₀) (a₁:=a) (b:=b) p m (uA ⊗ₜ[k] z)=-t :=
      nativeKellerMixedLeftAction_tmul21 F uA z
    rw [h0,hAct,map_neg]
  change -twist q (E (u-v)) = -twist (q+q*p) w + nativeKellerMixedLeftHomTerm21 F 0 q c uA z
  exact (congrArg (fun x => -twist q x) he).trans
    ((nativeKellerMixedBarLeftOneEval_phase21 q (q*p) w (c t)).trans
      (congrArg (fun x : D.X ((m+p)+q) => -twist (q+q*p) w+x) hc.symm))

#print axioms nativeKellerMixedBarLeftOneEvalDegree21
#print axioms nativeKellerMixedBarLeftOneOuter_eval21
#print axioms nativeKellerMixedBarLeftOneSeam_eval21
#print axioms nativeKellerMixedBarLeftOneSignedHom_compare21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
