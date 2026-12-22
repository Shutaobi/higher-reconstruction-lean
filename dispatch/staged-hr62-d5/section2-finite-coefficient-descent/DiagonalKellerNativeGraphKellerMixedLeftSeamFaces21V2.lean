import HigherReconstruction.DiagonalKellerNativeHochLastView21
import HigherReconstruction.DiagonalKellerNativeHochLastTensorSplit21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamAction21

/-! The A/P_F seam uses the last actual A letter. Its degree and
new cut are read from the native shape view. The actual tensor
split removes just the lifted singleton unit, then reassociates
to the already verified left action on the same P_F. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedLeftSeamFace21 {a₀ a₁ a₂ : S} {b₀ b : T}
    (v : NativeHochShape31 S a₁ a₂) (u : NativeHochShape31 T b₀ b) (p m : ℤ) :
    NativeKellerMixedInternalFace21 F
      (⟨a₀,b,nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀)),m,u⟩ : NativeGraphKellerIndex21 b₀ a₂) where
  target := ⟨a₁,b,v,p+m,u⟩
  degree_match := by
    intro q
    change (nativeHochDeg31 v+(p+m+nativeHochDeg31 u))+q =
      (nativeHochDeg31 (nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀)))+
        (m+nativeHochDeg31 u))+(q+1)
    rw [nativeHochShapeAppend_deg31]
    change (nativeHochDeg31 v+(p+m+nativeHochDeg31 u))+q =
      ((nativeHochDeg31 v+(p-1+0))+(m+nativeHochDeg31 u))+(q+1)
    omega
  linear :=
    (nativeKellerMixedLeftTensorAction21 F v u p m).comp
      ((TensorProduct.assoc k (nativeHochTensor31 L v) ((L.hom a₀ a₁).X p)
          ((M.hom b (F.obj a₀)).X m ⊗[k] nativeHochTensor31 M u)).toLinearMap.comp
        (TensorProduct.map (nativeHochLastTensorSplit21 L v a₀ p).toLinearMap LinearMap.id))

def nativeKellerMixedLeftSeamFacesFromView21 {a₀ a₂ : S} {b₀ b : T}
    (s : NativeHochShape31 S a₀ a₂) (u : NativeHochShape31 T b₀ b) (m : ℤ)
    (h : NativeHochLastView21 a₀ s) :
    List (NativeKellerMixedInternalFace21 F (⟨a₀,b,s,m,u⟩ : NativeGraphKellerIndex21 b₀ a₂)) := by
  cases h with
  | nil => exact []
  | last v p => exact [nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) v u p m]

def nativeKellerMixedLeftSeamFaces21 {b₀ : T} {a₂ : S} (I : NativeGraphKellerIndex21 b₀ a₂) :
    List (NativeKellerMixedInternalFace21 F I) := by
  rcases I with ⟨a,b,v,m,u⟩
  exact nativeKellerMixedLeftSeamFacesFromView21 F v u m (nativeHochLastView21 v)

theorem nativeKellerMixedLeftSeamFaces_append21 {a₀ a₁ a₂ : S} {b₀ b : T}
    (v : NativeHochShape31 S a₁ a₂) (u : NativeHochShape31 T b₀ b) (p m : ℤ) :
    nativeKellerMixedLeftSeamFaces21 F
      (⟨a₀,b,nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀)),m,u⟩ : NativeGraphKellerIndex21 b₀ a₂) =
      [nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) v u p m] := by
  change nativeKellerMixedLeftSeamFacesFromView21 F (nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀))) u m
    (nativeHochLastView21 (nativeHochShapeAppend31 v (.cons (z:=a₁) p (.nil a₀)))) = _
  rw [nativeHochLastView_append21]
  rfl

private theorem nativeKellerLastAppend_ne_zero21 {a y : S} (v : NativeHochShape31 S a y) (x : S) (p : ℤ) :
    nativeHochLength31 (nativeHochShapeAppend31 v (.cons (z:=a) p (.nil x))) ≠ 0 := by
  cases v <;> exact Nat.succ_ne_zero _

private theorem nativeKellerMixedLeftSeamFacesFromView_count21 {a₀ a₂ : S} {b₀ b : T}
    (s : NativeHochShape31 S a₀ a₂) (u : NativeHochShape31 T b₀ b) (m : ℤ)
    (h : NativeHochLastView21 a₀ s) :
    (nativeKellerMixedLeftSeamFacesFromView21 F s u m h).length =
      if nativeHochLength31 s=0 then 0 else 1 := by
  cases h with
  | nil => rfl
  | last v p =>
    change 1 = (if nativeHochLength31 (nativeHochShapeAppend31 v (.cons p (.nil a₀)))=0 then 0 else 1)
    rw [if_neg (nativeKellerLastAppend_ne_zero21 v a₀ p)]

theorem nativeKellerMixedLeftSeamFaces_count21 {b₀ : T} {a₂ : S} (I : NativeGraphKellerIndex21 b₀ a₂) :
    (nativeKellerMixedLeftSeamFaces21 F I).length = if nativeHochLength31 I.aPrefix=0 then 0 else 1 := by
  rcases I with ⟨a,b,v,m,u⟩
  exact nativeKellerMixedLeftSeamFacesFromView_count21 F v u m (nativeHochLastView21 v)

#print axioms nativeKellerMixedLeftSeamFace21
#print axioms nativeKellerMixedLeftSeamFaces_append21
#print axioms nativeKellerMixedLeftSeamFaces_count21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
