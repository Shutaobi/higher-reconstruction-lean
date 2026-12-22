import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHomProduct21

/-! The independent output differential of a literal mixed Hom
coefficient. It keeps the entire input tensor and the two ordered
ends; only the degree of the actual P_F output increases. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

theorem nativeKellerMixedOutputDegree21 (I : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ) :
    nativeGraphKellerCellOutDegree21 I q+1=nativeGraphKellerCellOutDegree21 I (q+1) := by
  unfold nativeGraphKellerCellOutDegree21
  omega

private theorem nativeKellerOutputTransport_apply21 {U : Type h} [AddCommGroup U] [Module k U]
    (Y : Cochain.{u,max u v} k) {i j : ℤ} (e : i=j) (C : U →ₗ[k] Y.X i) (x : U) :
    (Eq.ndrec (motive:=fun n => U →ₗ[k] Y.X n) C e) x = Eq.ndrec (motive:=Y.X) (C x) e := by
  cases e
  rfl

def nativeKellerMixedOutputD21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerLiteralHomProduct21 F (q+1) :=
  fun b a I =>
    Eq.ndrec (motive:=fun n => NativeGraphKellerCellInput21 F I →ₗ[k] (M.hom b (F.obj a)).X n)
      (((M.hom b (F.obj a)).d (nativeGraphKellerCellOutDegree21 I q)).comp (C b a I))
      (nativeKellerMixedOutputDegree21 I q)

theorem nativeKellerMixedOutputD_read21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (I : NativeGraphKellerIndex21 b₀ a₁) (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerMixedOutputD21 F q C b₀ a₁ I x =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        ((M.hom b₀ (F.obj a₁)).d (nativeGraphKellerCellOutDegree21 I q) (C b₀ a₁ I x))
        (nativeKellerMixedOutputDegree21 I q) :=
  nativeKellerOutputTransport_apply21 (M.hom b₀ (F.obj a₁)) (nativeKellerMixedOutputDegree21 I q) _ x

#print axioms nativeKellerMixedOutputDegree21
#print axioms nativeKellerMixedOutputD_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
