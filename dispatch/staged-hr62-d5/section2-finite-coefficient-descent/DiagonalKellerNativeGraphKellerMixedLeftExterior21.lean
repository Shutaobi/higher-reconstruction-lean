import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHomProduct21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOuterModule21

/-! The actual left exterior coefficient at a leading A letter.
The coefficient read is at the new A target before F(a) acts, so
this face is genuinely outside the same-corner interior list.
The left Hom sign is the previously checked −(−1)^(q+q*p). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

theorem nativeKellerMixedLeftOuterDegree21 {b₀ : T} {a₁ : S} (a₂ : S) (J : NativeGraphKellerIndex21 b₀ a₁)
    (p q : ℤ) :
    p+nativeGraphKellerCellOutDegree21 J q =
      nativeGraphKellerCellOutDegree21 (nativeGraphKellerIndexPrepend21 a₂ p J) (q+1) := by
  change p+((nativeHochDeg31 J.aPrefix+(J.middleDegree+nativeHochDeg31 J.bSuffix))+q) =
    ((p-1+nativeHochDeg31 J.aPrefix)+(J.middleDegree+nativeHochDeg31 J.bSuffix))+(q+1)
  omega

private def nativeKellerMixedLeftOuterUnsigned21 {b₀ : T} {a₁ a₂ : S}
    (J : NativeGraphKellerIndex21 b₀ a₁) (p q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) (nativeGraphKellerIndexPrepend21 a₂ p J) :=
  let E := TensorProduct.assoc k ((L.hom a₁ a₂).X p) (nativeHochTensor31 L J.aPrefix)
    ((M.hom J.cutB (F.obj J.cutA)).X J.middleDegree ⊗[k] nativeHochTensor31 M J.bSuffix)
  let μ := M.m (a:=b₀) (b:=F.obj a₁) (c:=F.obj a₂) (nativeKellerMixedLeftOuterDegree21 a₂ J p q)
  (TensorProduct.lift μ).comp ((TensorProduct.map (F.push a₁ a₂ p) (C b₀ a₁ J)).comp E.toLinearMap)

def nativeKellerMixedLeftOuterHead21 {b₀ : T} {a₁ a₂ : S}
    (J : NativeGraphKellerIndex21 b₀ a₁) (p q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) (nativeGraphKellerIndexPrepend21 a₂ p J) :=
  -twist (q+q*p) (nativeKellerMixedLeftOuterUnsigned21 F (a₂:=a₂) J p q C)

theorem nativeKellerMixedLeftOuterHead_pure21 {b₀ : T} {a₁ a₂ : S}
    (J : NativeGraphKellerIndex21 b₀ a₁) (p q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (a : (L.hom a₁ a₂).X p) (x : nativeHochTensor31 L J.aPrefix)
    (z : (M.hom J.cutB (F.obj J.cutA)).X J.middleDegree) (y : nativeHochTensor31 M J.bSuffix) :
    nativeKellerMixedLeftOuterHead21 F (a₂:=a₂) J p q C ((a ⊗ₜ[k] x) ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      nativeKellerMixedLeftOuterHomTerm21 F q (nativeKellerMixedLeftOuterDegree21 a₂ J p q)
        a (C b₀ a₁ J (x ⊗ₜ[k] (z ⊗ₜ[k] y))) := by
  have he : nativeKellerMixedLeftOuterUnsigned21 F (a₂:=a₂) J p q C ((a ⊗ₜ[k] x) ⊗ₜ[k] (z ⊗ₜ[k] y)) =
      M.m (a:=b₀) (b:=F.obj a₁) (c:=F.obj a₂) (nativeKellerMixedLeftOuterDegree21 a₂ J p q)
        (F.push a₁ a₂ p a) (C b₀ a₁ J (x ⊗ₜ[k] (z ⊗ₜ[k] y))) := by
    change (TensorProduct.lift (M.m (a:=b₀) (b:=F.obj a₁) (c:=F.obj a₂)
        (nativeKellerMixedLeftOuterDegree21 a₂ J p q)))
      (TensorProduct.map (F.push a₁ a₂ p) (C b₀ a₁ J)
        (TensorProduct.assoc k ((L.hom a₁ a₂).X p) (nativeHochTensor31 L J.aPrefix)
          ((M.hom J.cutB (F.obj J.cutA)).X J.middleDegree ⊗[k] nativeHochTensor31 M J.bSuffix)
          ((a ⊗ₜ[k] x) ⊗ₜ[k] (z ⊗ₜ[k] y)))) = _
    rw [TensorProduct.assoc_tmul,TensorProduct.map_tmul,TensorProduct.lift.tmul]
  by_cases e : (q+q*p)%2=0
  · simp only [nativeKellerMixedLeftOuterHead21,nativeKellerMixedLeftOuterHomTerm21,
      twist,if_pos e,LinearMap.neg_apply,he]
  · simp only [nativeKellerMixedLeftOuterHead21,nativeKellerMixedLeftOuterHomTerm21,
      twist,if_neg e,LinearMap.neg_apply,he]

def nativeKellerMixedLeftOuterD21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerLiteralHomProduct21 F (q+1) := by
  intro b₀ a₂ I
  rcases I with ⟨a,b,v,m,u⟩
  cases v with
  | nil => exact 0
  | @cons a₁ a₂ p v =>
    exact nativeKellerMixedLeftOuterHead21 F (a₂:=a₂)
      (⟨a,b,v,m,u⟩ : NativeGraphKellerIndex21 b₀ a₁) p q C

#print axioms nativeKellerMixedLeftOuterDegree21
#print axioms nativeKellerMixedLeftOuterHead_pure21
#print axioms nativeKellerMixedLeftOuterD21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
