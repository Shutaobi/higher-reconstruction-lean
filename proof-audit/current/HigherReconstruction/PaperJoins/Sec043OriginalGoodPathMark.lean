import HigherReconstruction.PaperJoins.Sec043OriginalGood0Ingress
import HigherReconstruction.HHCOSWindow

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHBarMap.DGSide
universe u
variable {k : Type u} [Field k]

/-- Quotient the actual strict unital algebra hom at degree zero. -/
def originalZeroAlgHom43 (P Q : Negative k)
    (F : StrictDG P.D.W P.D.d Q.D.W Q.D.d) : P.Trunc 0 →ₐ[k] Q.Trunc 0 :=
  (P.factor (Y := Q.good 0) 0 (F.thenMap (Q.projection 0))
    (fun _ hi => Q.trunc_below 0 hi)).alg

theorem originalZeroAlgHom_read43 (P Q : Negative k)
    (F : StrictDG P.D.W P.D.d Q.D.W Q.D.d) (x : H P.D 0) :
    originalZeroAlgHom43 P Q F (baseLabel P x) = baseLabel Q (F.onH 0 x) := by
  obtain ⟨a,rfl⟩ := (At.boundaries P.D.W P.D.d 0).mkQ_surjective x
  rfl

def originalZeroAlgEquiv43 (P Q : Negative k)
    (F : StrictDG P.D.W P.D.d Q.D.W Q.D.d) (q : Function.Bijective (F.onH 0)) :
    P.Trunc 0 ≃ₐ[k] Q.Trunc 0 :=
  AlgEquiv.ofBijective (originalZeroAlgHom43 P Q F) (by
    have h : ⇑(originalZeroAlgHom43 P Q F) ∘ ⇑(baseLabel P) =
        ⇑(baseLabel Q) ∘ ⇑(F.onH 0) := funext (originalZeroAlgHom_read43 P Q F)
    apply (Function.Bijective.of_comp_iff _ (baseLabel_bijective P)).mp
    exact (congrArg Function.Bijective h).mpr ((baseLabel_bijective Q).comp q))

private theorem zeroAlgEquiv_read43 (P Q : Negative k)
    (F : StrictDG P.D.W P.D.d Q.D.W Q.D.d) (q : Function.Bijective (F.onH 0)) (x : H P.D 0) :
    originalZeroAlgEquiv43 P Q F q (baseLabel P x) = baseLabel Q (F.onH 0 x) :=
  originalZeroAlgHom_read43 P Q F x

private def tauLabel43 (D : AlgebraDG k) (x : H D 0) : D.neg.Trunc 0 :=
  baseLabel D.neg ((D.inclEquiv 0 le_rfl).symm x)

private def tauEdge43 {A B : AlgebraDG k} (e : Edge A B) : A.neg.Trunc 0 ≃ₐ[k] B.neg.Trunc 0 :=
  originalZeroAlgEquiv43 A.neg B.neg e.tau.f (e.tau.qi 0)

private theorem tauEdge_read43 {A B : AlgebraDG k} (e : Edge A B) (x : H A 0) :
    tauEdge43 e (tauLabel43 A x) = tauLabel43 B (e.equiv 0 x) :=
  (zeroAlgEquiv_read43 A.neg B.neg e.tau.f (e.tau.qi 0) _).trans
    (congrArg (baseLabel B.neg) (e.tau_equiv 0 le_rfl x))

private def tauPath43 : {A B : AlgebraDG k} → Zigzag A B → A.neg.Trunc 0 ≃ₐ[k] B.neg.Trunc 0
  | _, _, .nil _ => AlgEquiv.refl
  | _, _, .fwd p e => (tauPath43 p).trans (tauEdge43 e)
  | _, _, .bwd p e => (tauPath43 p).trans (tauEdge43 e).symm

private theorem tauPath_read43 {A B : AlgebraDG k} (p : Zigzag A B) (x : H A 0) :
    tauPath43 p (tauLabel43 A x) = tauLabel43 B (p.equiv 0 x) := by
  induction p with
  | nil => simp [tauPath43, Zigzag.equiv_nil]
  | fwd p e ih =>
    rw [tauPath43, Zigzag.equiv_fwd, AlgEquiv.trans_apply, LinearEquiv.trans_apply,
      ih, tauEdge_read43]
  | bwd p e ih =>
    rw [tauPath43, Zigzag.equiv_bwd, AlgEquiv.trans_apply, LinearEquiv.trans_apply, ih]
    apply (tauEdge43 e).injective
    rw [AlgEquiv.apply_symm_apply, tauEdge_read43, LinearEquiv.apply_symm_apply]

private def cutNegative43 (X : Negative k) (c : ℤ) : Negative k :=
  ⟨X.good c, fun _ hi => X.trunc_above c hi⟩

private def cutEntry43 (X : Negative k) (c : ℤ) (hc : c ≤ 0) :
    X.Trunc 0 ≃ₐ[k] (X.good c).neg.Trunc 0 :=
  (originalZeroAlgEquiv43 X (cutNegative43 X c) (X.projection c)
    (X.cohomology_bijective c 0 hc)).trans
  (originalZeroAlgEquiv43 (X.good c).neg (cutNegative43 X c)
    (X.good c).incl ((X.good c).incl_bijective 0 le_rfl)).symm

private theorem cutEntry_read43 (X : Negative k) (c : ℤ) (hc : c ≤ 0) (x : H X.D 0) :
    cutEntry43 X c hc (baseLabel X x) = tauLabel43 (X.good c) ((X.projection c).onH 0 x) := by
  let Q := cutNegative43 X c
  let A := originalZeroAlgEquiv43 X Q (X.projection c) (X.cohomology_bijective c 0 hc)
  let B := originalZeroAlgEquiv43 (X.good c).neg Q (X.good c).incl
    ((X.good c).incl_bijective 0 le_rfl)
  let v := (X.projection c).onH 0 x
  let w := ((X.good c).inclEquiv 0 le_rfl).symm v
  change B.symm (A (baseLabel X x)) = baseLabel (X.good c).neg w
  apply B.injective
  rw [AlgEquiv.apply_symm_apply]
  have first : A (baseLabel X x) = baseLabel Q v :=
    zeroAlgEquiv_read43 X Q (X.projection c) (X.cohomology_bijective c 0 hc) x
  have last : B (baseLabel (X.good c).neg w) = baseLabel Q ((X.good c).incl.onH 0 w) :=
    zeroAlgEquiv_read43 (X.good c).neg Q (X.good c).incl ((X.good c).incl_bijective 0 le_rfl) w
  have e : (X.good c).incl.onH 0 w = v := ((X.good c).inclEquiv 0 le_rfl).apply_symm_apply v
  exact first.trans ((congrArg (baseLabel Q) e.symm).trans last.symm)

/-- No preselected algebra isomorphism, minimal models, nonzero assumption,
or compatibility witness. Every backward arrow contributes the inverse
of the corresponding unital algebra isomorphism. -/
def originalGoodPathMark43 (X Y : Negative k) (c : ℤ) (hc : c ≤ 0)
    (p : Zigzag (X.good c) (Y.good c)) : X.Trunc 0 ≃ₐ[k] Y.Trunc 0 :=
  ((cutEntry43 X c hc).trans (tauPath43 p)).trans (cutEntry43 Y c hc).symm

theorem originalGoodPathMark43_reads (X Y : Negative k) (c : ℤ) (hc : c ≤ 0)
    (p : Zigzag (X.good c) (Y.good c)) (x : H X.D 0) (y : H Y.D 0)
    (xy : p.equiv 0 ((X.projection c).onH 0 x) = (Y.projection c).onH 0 y) :
    baseLabel Y y = originalGoodPathMark43 X Y c hc p (baseLabel X x) := by
  apply (cutEntry43 Y c hc).injective
  change cutEntry43 Y c hc (baseLabel Y y) = cutEntry43 Y c hc
    ((cutEntry43 Y c hc).symm (tauPath43 p (cutEntry43 X c hc (baseLabel X x))))
  rw [AlgEquiv.apply_symm_apply, cutEntry_read43, cutEntry_read43, tauPath_read43, xy]

theorem originalGoodPathMark43_unique (X Y : Negative k) (c : ℤ) (hc : c ≤ 0)
    (p : Zigzag (X.good c) (Y.good c)) (φ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (read : ∀ (x : H X.D 0) (y : H Y.D 0),
      p.equiv 0 ((X.projection c).onH 0 x) = (Y.projection c).onH 0 y →
        baseLabel Y y = φ (baseLabel X x)) : φ = originalGoodPathMark43 X Y c hc p := by
  apply AlgEquiv.ext
  intro a
  obtain ⟨x,rfl⟩ := (baseLabel_bijective X).surjective a
  obtain ⟨y,hy⟩ := (Y.cohomology_bijective c 0 hc).surjective
    (p.equiv 0 ((X.projection c).onH 0 x))
  exact (read x y hy.symm).symm.trans (originalGoodPathMark43_reads X Y c hc p x y hy.symm)

#print axioms originalZeroAlgEquiv43
#print axioms originalGoodPathMark43
#print axioms originalGoodPathMark43_reads
#print axioms originalGoodPathMark43_unique
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
