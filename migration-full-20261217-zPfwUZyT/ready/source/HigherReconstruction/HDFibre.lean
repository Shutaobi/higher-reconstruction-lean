import HigherReconstruction.HDArc
import HigherReconstruction.HDSurface

/-!
# The actual family and its labelled central fibre under the same geometric input
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000


open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

attribute [local instance] Fibre.MF.scalars
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

variable {s : Symbols (Stable (Local.BaseRing c) M)}

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

theorem SurfaceData.forget (h : SurfaceData s A) : DataOn s := by
  obtain ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,germ,ok,cuts⟩ := h
  exact ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,germ⟩

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]

theorem SurfaceData.wired (h : SurfaceData s A) (U : Model c M) (q : U.actualCut) :
    Wired s U q A := by
  obtain ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,germ,ok,cuts⟩ := h
  letI := Affine.flat c
  have ac := Cech.twice (B:=(Cartan K)) (D:=(Surface c)) (M:=N) (i:=i) (d₀:=d₀) (d:=d)
      (j:=j) (g₀:=g₀) (g:=g) (Base K) aug bound terms compat (Local.BaseRing c)
  exact arc_wires (N:=N) (j:=j) (g₀:=g₀) (g:=g) (T:=T) U q ac terms ok germ cuts

#print axioms SurfaceData.forget
#print axioms SurfaceData.wired

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

