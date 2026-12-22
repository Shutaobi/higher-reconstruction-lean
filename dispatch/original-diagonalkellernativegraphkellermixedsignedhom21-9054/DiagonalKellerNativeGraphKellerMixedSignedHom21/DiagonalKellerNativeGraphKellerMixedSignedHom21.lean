import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHomProduct21

/-! Suspension past the actual A prefix on every literal Keller
Hom coefficient: multiply the existing reindex by (-1)^deg(A).
The graph arity already accounts for q+1; this is the additional
order-dependent phase. No comparison of differentials or named
chain shift is used in its construction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

private def nativeKellerCellPrefixPhase21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) :
    NativeGraphKellerCellHom21 F q I ≃ₗ[k] NativeGraphKellerCellHom21 F q I :=
  if nativeHochDeg31 I.aPrefix%2=0 then LinearEquiv.refl k _ else LinearEquiv.neg k

def nativeKellerMixedPrefixPhase21 (q : ℤ) :
    NativeGraphKellerLiteralHomProduct21 F q ≃ₗ[k] NativeGraphKellerLiteralHomProduct21 F q :=
  LinearEquiv.piCongrRight (fun _ => LinearEquiv.piCongrRight (fun _ =>
    LinearEquiv.piCongrRight (nativeKellerCellPrefixPhase21 F q)))

theorem nativeKellerMixedPrefixPhase_read21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (I : NativeGraphKellerIndex21 b₀ a₁) (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerMixedPrefixPhase21 F q C b₀ a₁ I x =
      twist (nativeHochDeg31 I.aPrefix) (C b₀ a₁ I x) := by
  change (nativeKellerCellPrefixPhase21 F q I (C b₀ a₁ I)) x =
    twist (nativeHochDeg31 I.aPrefix) (C b₀ a₁ I x)
  by_cases e : nativeHochDeg31 I.aPrefix%2=0
  · simp only [nativeKellerCellPrefixPhase21,twist,if_pos e,LinearEquiv.refl_apply]
  · simp only [nativeKellerCellPrefixPhase21,twist,if_neg e,LinearEquiv.neg_apply,LinearMap.neg_apply]

def nativeKellerMixedSignedHomEquiv21 (q : ℤ) :
    NativeGraphMixedCoeffs21 F (q+1) ≃ₗ[k] NativeGraphKellerLiteralHomProduct21 F q :=
  (nativeGraphKellerLiteralHomProductEquiv21 F q).trans (nativeKellerMixedPrefixPhase21 F q)

theorem nativeKellerMixedSignedHomEquiv_read21 (q : ℤ) (R : NativeGraphMixedCoeffs21 F (q+1))
    (I : NativeGraphKellerIndex21 b₀ a₁) (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerMixedSignedHomEquiv21 F q R b₀ a₁ I x =
      twist (nativeHochDeg31 I.aPrefix)
        (Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
          (R b₀ a₁ (nativeGraphKellerIndexShape21 F I)
            (nativeGraphKellerMixedTensorEquiv21 F I.aPrefix I.middleDegree I.bSuffix x))
          (nativeGraphKellerCellOutDegree_matches21 F I q)) := by
  calc
    _ = twist (nativeHochDeg31 I.aPrefix) (nativeGraphKellerLiteralHomProductEquiv21 F q R b₀ a₁ I x) :=
      nativeKellerMixedPrefixPhase_read21 F q (nativeGraphKellerLiteralHomProductEquiv21 F q R) I x
    _ = _ := congrArg (twist (nativeHochDeg31 I.aPrefix))
      (nativeGraphKellerLiteralHomProductEquiv_read21 F q R b₀ a₁ I x)

#print axioms nativeKellerMixedPrefixPhase_read21
#print axioms nativeKellerMixedSignedHomEquiv_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
