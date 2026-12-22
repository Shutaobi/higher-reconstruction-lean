import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSeamAction21

/-! The P_F/B seam in the typed finite face list. Its existence is
read only from the first literal B slot, and it changes the middle
degree and B cut exactly as the strict right module action does. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedRightSeamFace21 {a a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b₁) (m p : ℤ) :
    NativeKellerMixedInternalFace21 F
      (⟨a,b₂,v,m,.cons (z:=b₂) p u⟩ : NativeGraphKellerIndex21 b₀ a₁) where
  target := ⟨a,b₁,v,m+p,u⟩
  degree_match := by
    intro q
    change (nativeHochDeg31 v+(m+p+nativeHochDeg31 u))+q =
      (nativeHochDeg31 v+(m+(p-1+nativeHochDeg31 u)))+(q+1)
    omega
  linear := nativeKellerMixedRightTensorAction21 F v u m p

def nativeKellerMixedRightSeamFaces21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁) :
    List (NativeKellerMixedInternalFace21 F I) := by
  rcases I with ⟨a,b,v,m,u⟩
  exact NativeHochShape31.rec
    (motive:=fun b t => List (NativeKellerMixedInternalFace21 F
      (⟨a,b,v,m,t⟩ : NativeGraphKellerIndex21 b₀ a₁)))
    [] (fun {_ _} p t _ => [nativeKellerMixedRightSeamFace21 F v t m p]) u

theorem nativeKellerMixedRightSeamFaces_count21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁) :
    (nativeKellerMixedRightSeamFaces21 F I).length = if nativeHochLength31 I.bSuffix=0 then 0 else 1 := by
  rcases I with ⟨a,b,v,m,u⟩
  cases u with
  | nil => rfl
  | cons p t =>
    change 1 = (if nativeHochLength31 t+1=0 then 0 else 1)
    rw [if_neg (show ¬nativeHochLength31 t+1=0 by omega)]

theorem nativeKellerMixedRightSeamFaces_cons21 {a a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b₁) (m p : ℤ) :
    nativeKellerMixedRightSeamFaces21 F
      (⟨a,b₂,v,m,.cons (z:=b₂) p u⟩ : NativeGraphKellerIndex21 b₀ a₁) =
      [nativeKellerMixedRightSeamFace21 F v u m p] :=
  rfl

#print axioms nativeKellerMixedRightSeamFace21
#print axioms nativeKellerMixedRightSeamFaces_count21
#print axioms nativeKellerMixedRightSeamFaces_cons21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
