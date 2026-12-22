import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightExterior21

/-! The actual right exterior of the independent bar with an
appended final B letter equals the signed original finalFace.
Evaluate only the same shortened B row and keep both degree
transports on the same P_F output. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedRightOuterD_append21 {a a₁ : S} {b₀ b₁ b : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₁ b) (m p q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) :
    let J : NativeGraphKellerIndex21 b₁ a₁ := ⟨a,b,v,m,u⟩
    nativeKellerMixedRightOuterD21 F q C b₀ a₁ (nativeKellerMixedAppendLastB21 J b₀ p) =
      nativeKellerMixedRightOuterLast21 F J b₀ p q C := by
  intro J
  dsimp only [J,nativeKellerMixedAppendLastB21,nativeKellerMixedRightOuterD21]
  rw [nativeHochLastView_append21]
  rfl

theorem nativeKellerMixedRightOuterD_nil21 {a a₁ : S} {b : T}
    (v : NativeHochShape31 S a a₁) (m q : ℤ)
    (C : NativeGraphKellerLiteralHomProduct21 F q) :
    nativeKellerMixedRightOuterD21 F q C b a₁ (⟨a,b,v,m,.nil b⟩ : NativeGraphKellerIndex21 b a₁) = 0 :=
  rfl

private theorem nativeKellerRightExterior_degreeTransport21 {a₁ : S} {b₀ b₁ : T} {p s s' n : ℤ}
    (d q : ℤ) (h : s+p=n) (h' : s'+p=n) (e : s=s')
    (c : (M.hom b₁ (F.obj a₁)).X s) (b : (M.hom b₀ b₁).X p) :
    nativeKellerMixedRightOuterHomTerm21 F d q h c b =
      nativeKellerMixedRightOuterHomTerm21 F d q h'
        (Eq.ndrec (motive:=(M.hom b₁ (F.obj a₁)).X) c e) b := by
  cases e
  rfl

theorem nativeKellerMixedSignedRightExterior_match21 {a a₁ : S} {b₀ b₁ b : T} {p m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₁ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X m)
    (y : nativeHochTuple31 M u) (y₀ : (M.hom b₀ b₁).X p) :
    let J : NativeGraphKellerIndex21 b₁ a₁ := ⟨a,b,v,m,u⟩
    let I := nativeKellerMixedAppendLastB21 J b₀ p
    let X := nativeHochPureTensor31 (L:=L) v x
    let Z := nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 u (.cons (z:=b₁) p (.nil b₀)))
      (nativeHochTupleAppend31 u (.cons (z:=b₁) p (.nil b₀)) y (y₀,PUnit.unit))
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let W := literalMixedGraphWalk21 F vv z uu
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let e : nativeGraphKellerCellOutDegree21 J q=W.deg+(q+1) :=
      ((congrArg (fun j : ℤ => j+(q+1)) (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans
        (nativeGraphKellerCellOutDegree_matches21 F J q)).symm
    let h : W.deg+(p-1+0)+(q+1)+1=n := by
      have hh : nativeGraphKellerCellOutDegree21 J q+p=n := nativeKellerMixedRightOuterDegree21 J b₀ p q
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    nativeKellerMixedRightOuterD21 F q C b₀ a₁ I (X ⊗ₜ[k] (z ⊗ₜ[k] Z)) =
      twist (nativeHochDeg31 v) (-finalFace (n:=n) g W ((right F).push b₀ b₁ p y₀) h) := by
  intro J I X Z vv uu W n e h g C
  let Y := nativeHochPureTensor31 (L:=M) u y
  have hC : Eq.ndrec (motive:=(M.hom b₁ (F.obj a₁)).X) (C b₁ a₁ J (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) e =
      twist (nativeHochDeg31 v) (g W rfl) :=
    nativeKellerMixedSignedRawCoeff_atDegree21 F R v u x z y e
  have hv : vv.deg=nativeHochDeg31 v := nativeHochFill_deg31 v x
  have hu : uu.deg=nativeHochDeg31 u := nativeHochFill_deg31 u y
  have hRight := literalMixedGraphKellerRightOuter21 F g vv z uu y₀ h
  rw [hv,hu] at hRight
  let d := nativeHochDeg31 v+(m+nativeHochDeg31 u)
  let h₀ : nativeGraphKellerCellOutDegree21 J q+p=n := nativeKellerMixedRightOuterDegree21 J b₀ p q
  let h₁ : W.deg+(q+1)+p=n := by omega
  let A := X ⊗ₜ[k] (z ⊗ₜ[k] Z)
  let c := C b₁ a₁ J (X ⊗ₜ[k] (z ⊗ₜ[k] Y))
  calc
    _ = nativeKellerMixedRightOuterLast21 F J b₀ p q C A :=
      congrArg (fun H : NativeGraphKellerCellHom21 F (q+1) I => H A)
        (nativeKellerMixedRightOuterD_append21 F (b₀:=b₀) v u m p q C)
    _ = nativeKellerMixedRightOuterHomTerm21 F d q h₀ c y₀ :=
      nativeKellerMixedRightOuterLast_pure21 F J q C X z y y₀
    _ = nativeKellerMixedRightOuterHomTerm21 F d q h₁
        (Eq.ndrec (motive:=(M.hom b₁ (F.obj a₁)).X) c e) y₀ :=
      nativeKellerRightExterior_degreeTransport21 F d q h₀ h₁ e c y₀
    _ = nativeKellerMixedRightOuterHomTerm21 F d q h₁ (twist (nativeHochDeg31 v) (g W rfl)) y₀ :=
      congrArg (fun Y' : (M.hom b₁ (F.obj a₁)).X (W.deg+(q+1)) =>
        nativeKellerMixedRightOuterHomTerm21 F d q h₁ Y' y₀) hC
    _ = _ := hRight.symm

#print axioms nativeKellerMixedRightOuterD_append21
#print axioms nativeKellerMixedRightOuterD_nil21
#print axioms nativeKellerMixedSignedRightExterior_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
