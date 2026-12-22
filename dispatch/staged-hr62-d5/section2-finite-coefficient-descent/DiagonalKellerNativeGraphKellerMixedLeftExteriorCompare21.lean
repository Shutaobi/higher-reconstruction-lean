import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedAtDegree21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftExterior21

/-! The exterior A comparison at a real leading A letter. The
cochain reader is applied at the shorter row and then transported
to that old row's literal Walk degree. The actual action uses the
same F(a), checked without identifying the two degree expressions
by a change of model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerLeftExterior_degreeTransport21 {a₁ a₂ : S} {b₀ : T} {p s s' n : ℤ}
    (q : ℤ) (h : p+s=n) (h' : p+s'=n) (e : s=s')
    (a : (L.hom a₁ a₂).X p) (c : (M.hom b₀ (F.obj a₁)).X s) :
    nativeKellerMixedLeftOuterHomTerm21 F q h a c =
      nativeKellerMixedLeftOuterHomTerm21 F q h' a (Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) c e) := by
  cases e
  rfl

theorem nativeKellerMixedSignedLeftExterior_match21 {a a₁ a₂ : S} {b₀ b : T} {p m q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (aₓ : (L.hom a₁ a₂).X p)
    (z : (M.hom b (F.obj a)).X m) (y : nativeHochTuple31 M u) :
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,m,u⟩
    let I := nativeGraphKellerIndexPrepend21 a₂ p J
    let X := nativeHochPureTensor31 (L:=L) v x
    let Y := nativeHochPureTensor31 (L:=M) u y
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let W := literalMixedGraphWalk21 F vv z uu
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let e : nativeGraphKellerCellOutDegree21 J q=W.deg+(q+1) :=
      ((congrArg (fun j : ℤ => j+(q+1)) (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans
        (nativeGraphKellerCellOutDegree_matches21 F J q)).symm
    let h : p-1+W.deg+(q+1)+1=n := by
      have hh : p+nativeGraphKellerCellOutDegree21 J q=n := nativeKellerMixedLeftOuterDegree21 a₂ J p q
      omega
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    nativeKellerMixedLeftOuterD21 F q C b₀ a₂ I ((aₓ ⊗ₜ[k] X) ⊗ₜ[k] (z ⊗ₜ[k] Y)) =
      twist (p-1+nativeHochDeg31 v)
        (-front (n:=n) g (literalMixedGraphWalk21 F (Walk.cons aₓ vv) z uu) h) := by
  intro J I X Y vv uu W n e h g C
  have hC : Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) e =
      twist (nativeHochDeg31 v) (g W rfl) :=
    nativeKellerMixedSignedRawCoeff_atDegree21 F R v u x z y e
  have hv : vv.deg=nativeHochDeg31 v := nativeHochFill_deg31 v x
  have hA := literalMixedGraphKellerLeftOuter21 F g aₓ vv z uu h
  rw [hv] at hA
  let h₀ : p+nativeGraphKellerCellOutDegree21 J q=n := nativeKellerMixedLeftOuterDegree21 a₂ J p q
  let h₁ : p+(W.deg+(q+1))=n := by omega
  calc
    _ = nativeKellerMixedLeftOuterHomTerm21 F q h₀ aₓ (C b₀ a₁ J (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) :=
      nativeKellerMixedLeftOuterHead_pure21 F (a₂:=a₂) J p q C aₓ X z Y
    _ = nativeKellerMixedLeftOuterHomTerm21 F q h₁ aₓ
        (Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) e) :=
      nativeKellerLeftExterior_degreeTransport21 F q h₀ h₁ e aₓ _
    _ = nativeKellerMixedLeftOuterHomTerm21 F q h₁ aₓ (twist (nativeHochDeg31 v) (g W rfl)) :=
      congrArg (nativeKellerMixedLeftOuterHomTerm21 F (b:=b₀) q h₁ aₓ) hC
    _ = _ := hA.symm

#print axioms nativeKellerMixedSignedLeftExterior_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
