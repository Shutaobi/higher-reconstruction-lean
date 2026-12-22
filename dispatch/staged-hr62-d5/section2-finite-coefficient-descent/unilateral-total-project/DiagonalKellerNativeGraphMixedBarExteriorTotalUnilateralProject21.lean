import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotal21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftNilAug21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorRightNilAug21

/-! The two literal unilateral defects are placed in the same ordinary
exterior total. Each absorbs only its own exterior when its own bar
side is empty, inserts the exact original closed unit, and preserves
the opposite shape and degree. No chain or homotopy law is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped Classical DirectSum

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalLeftNilTarget21 {n : ℤ} {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r=n) :
    NativeKellerMixedBarExteriorIndex21 S T n :=
  ⟨b₀,a,⟨a,b₁,.nil a,j+m,vB⟩,0,r,
    (nativeKellerMixedBarExteriorLeftNil_degree21 (a:=a) (c:=c) vB r (rfl : j+m=j+m)).trans e⟩

def nativeKellerMixedBarExteriorTotalRightNilTarget21 {n : ℤ} {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r=n) :
    NativeKellerMixedBarExteriorIndex21 S T n :=
  ⟨b,a₁,⟨c,b,vA,m+r,.nil b⟩,j,0,
    (nativeKellerMixedBarExteriorRightNil_degree21 (b:=b) (b₁:=b₁) vA j (rfl : m+r=m+r)).trans e⟩

def nativeKellerMixedBarExteriorTotalLeftNilPlaced21 {n : ℤ} {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r=n) :
    NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r →ₗ[k]
      NativeKellerMixedBarExteriorTotal21 F a b n :=
  (nativeKellerMixedBarExteriorTotalPut21 F a b n (nativeKellerMixedBarExteriorTotalLeftNilTarget21 a vB j m r e)).comp
    ((nativeKellerMixedBarExteriorLeftNilSection21 F a b vB (j+m) r).comp
      (nativeKellerMixedBarExteriorLeftNilAug21 F a b (c:=c) vB r (rfl : j+m=j+m)))

def nativeKellerMixedBarExteriorTotalRightNilPlaced21 {n : ℤ} {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r=n) :
    NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r →ₗ[k]
      NativeKellerMixedBarExteriorTotal21 F a b n :=
  (nativeKellerMixedBarExteriorTotalPut21 F a b n (nativeKellerMixedBarExteriorTotalRightNilTarget21 b vA j m r e)).comp
    ((nativeKellerMixedBarExteriorRightNilSection21 F a b vA j (m+r)).comp
      (nativeKellerMixedBarExteriorRightNilAug21 F a b (b₁:=b₁) vA j (rfl : m+r=m+r)))

def nativeKellerMixedBarExteriorTotalLeftProjectCell21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,vB⟩,j,r,e⟩
  cases vA with
  | nil => exact nativeKellerMixedBarExteriorTotalLeftNilPlaced21 F a b vB j m r e
  | cons _ _ => exact 0

def nativeKellerMixedBarExteriorTotalRightProjectCell21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n) :
    NativeKellerMixedBarGradedExteriorCell21 F a b n i →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n := by
  rcases i with ⟨b₀,a₁,⟨c,d,vA,m,vB⟩,j,r,e⟩
  cases vB with
  | nil => exact nativeKellerMixedBarExteriorTotalRightNilPlaced21 F a b vA j m r e
  | cons _ _ => exact 0

def nativeKellerMixedBarExteriorTotalLeftProject21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  DirectSum.toModule k (NativeKellerMixedBarExteriorIndex21 S T n)
    (NativeKellerMixedBarExteriorTotal21 F a b n) (nativeKellerMixedBarExteriorTotalLeftProjectCell21 F a b n)

def nativeKellerMixedBarExteriorTotalRightProject21 (n : ℤ) :
    NativeKellerMixedBarExteriorTotal21 F a b n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  DirectSum.toModule k (NativeKellerMixedBarExteriorIndex21 S T n)
    (NativeKellerMixedBarExteriorTotal21 F a b n) (nativeKellerMixedBarExteriorTotalRightProjectCell21 F a b n)

theorem nativeKellerMixedBarExteriorTotalLeftProject_put21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalLeftProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalLeftProjectCell21 F a b n i x := by
  simp only [nativeKellerMixedBarExteriorTotalLeftProject21,nativeKellerMixedBarExteriorTotalPut21,DirectSum.toModule_lof]

theorem nativeKellerMixedBarExteriorTotalRightProject_put21 (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalRightProject21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x) =
      nativeKellerMixedBarExteriorTotalRightProjectCell21 F a b n i x := by
  simp only [nativeKellerMixedBarExteriorTotalRightProject21,nativeKellerMixedBarExteriorTotalPut21,DirectSum.toModule_lof]

theorem nativeKellerMixedBarExteriorTotalLeftProject_nil21 {n : ℤ} {c : S} {b₀ b₁ : T}
    (vB : NativeHochShape31 T b₀ b₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,.nil c,m,vB⟩ : NativeGraphKellerIndex21 b₀ c) j r) :
    nativeKellerMixedBarExteriorTotalLeftProject21 F a b n
        (nativeKellerMixedBarExteriorTotalPut21 F a b n ⟨b₀,c,⟨c,b₁,.nil c,m,vB⟩,j,r,e⟩ x) =
      nativeKellerMixedBarExteriorTotalLeftNilPlaced21 F a b vB j m r e x :=
  nativeKellerMixedBarExteriorTotalLeftProject_put21 F a b n ⟨b₀,c,⟨c,b₁,.nil c,m,vB⟩,j,r,e⟩ x

theorem nativeKellerMixedBarExteriorTotalRightProject_nil21 {n : ℤ} {c a₁ : S} {b₁ : T}
    (vA : NativeHochShape31 S c a₁) (j m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21 (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r=n)
    (x : NativeKellerMixedBarExteriorCell21 F a b (⟨c,b₁,vA,m,.nil b₁⟩ : NativeGraphKellerIndex21 b₁ a₁) j r) :
    nativeKellerMixedBarExteriorTotalRightProject21 F a b n
        (nativeKellerMixedBarExteriorTotalPut21 F a b n ⟨b₁,a₁,⟨c,b₁,vA,m,.nil b₁⟩,j,r,e⟩ x) =
      nativeKellerMixedBarExteriorTotalRightNilPlaced21 F a b vA j m r e x :=
  nativeKellerMixedBarExteriorTotalRightProject_put21 F a b n ⟨b₁,a₁,⟨c,b₁,vA,m,.nil b₁⟩,j,r,e⟩ x

#print axioms nativeKellerMixedBarExteriorTotalLeftProject21
#print axioms nativeKellerMixedBarExteriorTotalRightProject21
#print axioms nativeKellerMixedBarExteriorTotalLeftProject_put21
#print axioms nativeKellerMixedBarExteriorTotalRightProject_put21
#print axioms nativeKellerMixedBarExteriorTotalLeftProject_nil21
#print axioms nativeKellerMixedBarExteriorTotalRightProject_nil21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
