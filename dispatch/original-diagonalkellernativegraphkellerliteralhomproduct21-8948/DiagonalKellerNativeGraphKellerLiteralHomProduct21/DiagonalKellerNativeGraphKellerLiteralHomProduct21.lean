import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHom21
import HigherReconstruction.DiagonalKellerNativeGraphKellerProductReindex21

/-! The full original mixed graph coefficient product, reindexed into
Keller's literal Hom operands in degree q. This is a linear equivalence
of graded cells, with no postulated chain or Morita identification. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

abbrev NativeGraphKellerLiteralHomProduct21 (q : ℤ) :=
  ∀ (b₀ : T) (a₁ : S) (I : NativeGraphKellerIndex21 b₀ a₁), NativeGraphKellerCellHom21 F q I

def nativeGraphKellerLiteralHomProductEquiv21 (q : ℤ) :
    NativeGraphMixedCoeffs21 F (q+1) ≃ₗ[k] NativeGraphKellerLiteralHomProduct21 F q :=
  (nativeGraphKellerMixedProductEquiv21 F (q+1)).trans
    (LinearEquiv.piCongrRight (fun _ => LinearEquiv.piCongrRight (fun _ =>
      LinearEquiv.piCongrRight (nativeGraphKellerCellHomEquiv21 F q))))

theorem nativeGraphKellerLiteralHomProductEquiv_read21 (q : ℤ)
    (R : NativeGraphMixedCoeffs21 F (q+1)) (b₀ : T) (a₁ : S) (I : NativeGraphKellerIndex21 b₀ a₁)
    (x : NativeGraphKellerCellInput21 F I) :
    nativeGraphKellerLiteralHomProductEquiv21 F q R b₀ a₁ I x =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        (R b₀ a₁ (nativeGraphKellerIndexShape21 F I)
          (nativeGraphKellerMixedTensorEquiv21 F I.aPrefix I.middleDegree I.bSuffix x))
        (nativeGraphKellerCellOutDegree_matches21 F I q) :=
  nativeGraphKellerCellHomEquiv_read21 F q I (R b₀ a₁ (nativeGraphKellerIndexShape21 F I)) x

#print axioms nativeGraphKellerLiteralHomProductEquiv21
#print axioms nativeGraphKellerLiteralHomProductEquiv_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
