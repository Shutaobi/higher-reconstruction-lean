import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftExteriorCompare21
import HigherReconstruction.DiagonalKellerLiteralMixedZeroEmptyExterior21

/-! The actual front contribution for every left shape on the
mixed zero extension. The original leading A arrow uses the
same left exterior; if A is empty the old front consumes P_F
and the resulting pure-B coefficient is genuinely zero. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedSignedLeftExterior_onZeroExtension21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (C₀ : NativeGraphMixedCoeffs21 F (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    ∀ x : nativeHochTuple31 L v,
    let R := (nativeGraphEndpointSplit21 F (q+1)).symm (0,(0,C₀))
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let n := nativeGraphKellerCellOutDegree21 I (q+1)
    let vv := nativeHochFill31 L v x
    let uu := nativeHochFill31 M u y
    let W := literalMixedGraphWalk21 F vv z uu
    let g : TermsAt (glue F) (q+1) := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) (q+1)).symm R).val
    let h : W.deg+(q+1)+1=n := by
      dsimp only [W,vv,uu,n,I,nativeGraphKellerCellOutDegree21]
      rw [literalMixedGraphWalk_degree21,nativeHochFill_deg31,nativeHochFill_deg31]
      omega
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    nativeKellerMixedLeftOuterD21 F q C b₀ a₁ I A =
      twist (nativeHochDeg31 v) (-front (L:=glue F) (n:=n) g W h) := by
  cases v with
  | nil =>
    intro x R I A n vv uu W g h C
    have e : nativeKellerMixedLeftOuterD21 F q C b₀ a I=0 := rfl
    have hg : (show (M.hom b₀ (F.obj a)).X n from front (L:=glue F) (n:=n) g W h)=0 :=
      nativeKellerMixedZeroExtension_frontEmptyA21 F C₀ z uu h
    rw [e,LinearMap.zero_apply]
    have ht : 0 = twist (nativeHochDeg31 (NativeHochShape31.nil a))
        (-(0 : (M.hom b₀ (F.obj a)).X n)) := by
      rw [neg_zero,DiagonalEnriched.twist_zero]
    exact ht.trans (congrArg (fun c : (M.hom b₀ (F.obj a)).X n =>
      twist (nativeHochDeg31 (NativeHochShape31.nil a)) (-c)) hg.symm)
  | cons _ v =>
    intro x R I A n vv uu W g h C
    exact nativeKellerMixedSignedLeftExterior_match21 F R v u x.2 x.1 z y

#print axioms nativeKellerMixedSignedLeftExterior_onZeroExtension21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
