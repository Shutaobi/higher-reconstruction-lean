import HigherReconstruction.DiagonalKellerNativeGraphKellerIndex21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedTensor21
import Mathlib.Algebra.Module.Equiv.Basic

/-! Literal homogeneous Hom coefficient of Keller's mixed bar.
The inputs are the original A/P_F/B tensor factors, and the output is
P_F at the actual outside ordered pair. Only degree transport and
linear Hom pre/post composition are used; no differential is defined. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

abbrev NativeGraphKellerCellInput21 (I : NativeGraphKellerIndex21 b₀ a₁) :=
  nativeHochTensor31 L I.aPrefix ⊗[k]
    ((M.hom I.cutB (F.obj I.cutA)).X I.middleDegree ⊗[k] nativeHochTensor31 M I.bSuffix)

def nativeGraphKellerCellOutDegree21 (I : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ) : ℤ :=
  (nativeHochDeg31 I.aPrefix + (I.middleDegree + nativeHochDeg31 I.bSuffix)) + q

abbrev NativeGraphKellerCellHom21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) :=
  NativeGraphKellerCellInput21 F I →ₗ[k]
    (M.hom b₀ (F.obj a₁)).X (nativeGraphKellerCellOutDegree21 I q)

theorem nativeGraphKellerCellOutDegree_matches21 (I : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ) :
    nativeHochDeg31 (nativeGraphKellerIndexShape21 F I)+(q+1) =
      nativeGraphKellerCellOutDegree21 I q := by
  calc
    _ = (nativeHochDeg31 I.aPrefix + (I.middleDegree + nativeHochDeg31 I.bSuffix)) + ((q+1)-1) :=
      nativeGraphMixedShape_output_degree21 F I.aPrefix I.middleDegree I.bSuffix (q+1)
    _ = _ := by unfold nativeGraphKellerCellOutDegree21; omega

private def nativeGraphKellerOutCast21 (Y : Cochain.{u,h} k) {i j : ℤ} (e : i=j) :
    Y.X i ≃ₗ[k] Y.X j := by
  cases e
  exact LinearEquiv.refl k (Y.X i)

private theorem nativeGraphKellerOutCast_apply21 (Y : Cochain.{u,h} k) {i j : ℤ}
    (e : i=j) (x : Y.X i) : nativeGraphKellerOutCast21 Y e x = Eq.ndrec (motive:=Y.X) x e := by
  cases e
  rfl

def nativeGraphKellerCellHomEquiv21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁) :
    (nativeHochTensor31 (glue F) (nativeGraphKellerIndexShape21 F I) →ₗ[k]
      ((glue F).hom (.inr b₀) (.inl a₁)).X (nativeHochDeg31 (nativeGraphKellerIndexShape21 F I)+(q+1))) ≃ₗ[k]
    NativeGraphKellerCellHom21 F q I :=
  LinearEquiv.arrowCongr
    (nativeGraphKellerMixedTensorEquiv21 F I.aPrefix I.middleDegree I.bSuffix).symm
    (nativeGraphKellerOutCast21 (M.hom b₀ (F.obj a₁)) (nativeGraphKellerCellOutDegree_matches21 F I q))

theorem nativeGraphKellerCellHomEquiv_read21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁)
    (f : nativeHochTensor31 (glue F) (nativeGraphKellerIndexShape21 F I) →ₗ[k]
      ((glue F).hom (.inr b₀) (.inl a₁)).X (nativeHochDeg31 (nativeGraphKellerIndexShape21 F I)+(q+1)))
    (x : NativeGraphKellerCellInput21 F I) :
    nativeGraphKellerCellHomEquiv21 F q I f x =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        (f (nativeGraphKellerMixedTensorEquiv21 F I.aPrefix I.middleDegree I.bSuffix x))
        (nativeGraphKellerCellOutDegree_matches21 F I q) := by
  calc
    _ = nativeGraphKellerOutCast21 (M.hom b₀ (F.obj a₁))
        (nativeGraphKellerCellOutDegree_matches21 F I q)
        (f (nativeGraphKellerMixedTensorEquiv21 F I.aPrefix I.middleDegree I.bSuffix x)) := rfl
    _ = _ := nativeGraphKellerOutCast_apply21 _ _ _

#print axioms nativeGraphKellerCellOutDegree_matches21
#print axioms nativeGraphKellerCellHomEquiv21
#print axioms nativeGraphKellerCellHomEquiv_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
