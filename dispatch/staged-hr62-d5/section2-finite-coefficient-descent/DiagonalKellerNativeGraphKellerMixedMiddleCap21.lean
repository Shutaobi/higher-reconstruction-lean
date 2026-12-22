import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21

/-! Partially evaluate a real homogeneous mixed Hom coefficient at
its untouched A/B inputs after the P_F unary face. Only the middle
entry remains linear, and its output is placed in the exact degree
of the original row. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

private def nativeKellerMixedMiddleSlotPack21 (I : NativeGraphKellerIndex21 b₀ a₁)
    (X : nativeHochTensor31 L I.aPrefix) (Y : nativeHochTensor31 M I.bSuffix) :
    (M.hom I.cutB (F.obj I.cutA)).X (I.middleDegree+1) →ₗ[k]
      NativeGraphKellerCellInput21 F (nativeKellerMixedInternalFaceMiddleD21 F I).target :=
  let P := (M.hom I.cutB (F.obj I.cutA)).X (I.middleDegree+1)
  (TensorProduct.mk k (nativeHochTensor31 L I.aPrefix) (P ⊗[k] nativeHochTensor31 M I.bSuffix) X).comp
    ((TensorProduct.mk k P (nativeHochTensor31 M I.bSuffix)).flip Y)

private theorem nativeKellerMiddleCapTransport_apply21 {U : Type h} [AddCommGroup U] [Module k U]
    (Y : Cochain.{u,max u v} k) {i j : ℤ} (e : i=j) (C : U →ₗ[k] Y.X i) (x : U) :
    (Eq.ndrec (motive:=fun n => U →ₗ[k] Y.X n) C e) x = Eq.ndrec (motive:=Y.X) (C x) e := by
  cases e
  rfl

def nativeKellerMixedMiddleCap21 (I : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ)
    (X : nativeHochTensor31 L I.aPrefix) (Y : nativeHochTensor31 M I.bSuffix)
    (C : ∀ (b : T) (a : S) (J : NativeGraphKellerIndex21 b a), NativeGraphKellerCellHom21 F q J) :
    (M.hom I.cutB (F.obj I.cutA)).X (I.middleDegree+1) →ₗ[k]
      (M.hom b₀ (F.obj a₁)).X (nativeGraphKellerCellOutDegree21 I (q+1)) :=
  let J := nativeKellerMixedInternalFaceMiddleD21 F I
  Eq.ndrec (motive:=fun n =>
      (M.hom I.cutB (F.obj I.cutA)).X (I.middleDegree+1) →ₗ[k] (M.hom b₀ (F.obj a₁)).X n)
    ((C b₀ a₁ J.target).comp (nativeKellerMixedMiddleSlotPack21 F I X Y)) (J.degree_match q)

theorem nativeKellerMixedMiddleCap_read21 (I : NativeGraphKellerIndex21 b₀ a₁) (q : ℤ)
    (X : nativeHochTensor31 L I.aPrefix) (Y : nativeHochTensor31 M I.bSuffix)
    (C : ∀ (b : T) (a : S) (J : NativeGraphKellerIndex21 b a), NativeGraphKellerCellHom21 F q J)
    (z : (M.hom I.cutB (F.obj I.cutA)).X (I.middleDegree+1)) :
    let J := nativeKellerMixedInternalFaceMiddleD21 F I
    nativeKellerMixedMiddleCap21 F I q X Y C z =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        (C b₀ a₁ J.target (X ⊗ₜ[k] (z ⊗ₜ[k] Y))) (J.degree_match q) := by
  intro J
  exact nativeKellerMiddleCapTransport_apply21 (M.hom b₀ (F.obj a₁)) (J.degree_match q)
    ((C b₀ a₁ J.target).comp (nativeKellerMixedMiddleSlotPack21 F I X Y)) z

#print axioms nativeKellerMixedMiddleCap21
#print axioms nativeKellerMixedMiddleCap_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
