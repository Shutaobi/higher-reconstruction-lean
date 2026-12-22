import HigherReconstruction.GJCovers
import HigherReconstruction.GJFromDisk

/-!
# The comparison theorem including both base changes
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

/-- A single completed stable identification, from pre-base-change
Čech and marked affine presentation data and geometric pushforward
comparisons. The time inclusion is exactly the geometric one. -/
theorem identify {s : Symbols (Stable (Local.BaseRing c) M)} (h : Realized s) : Identified s := by
  obtain ⟨action,align,Λ,E,A,rΛ,rE,rA,aΛ,aE,aA,N,nAdd,nMod,sΛ,sE,sN,sA,kA,tA,
     i,d₀,d,j,g₀,g,q,q',D,v,w,aug,bound,flat,compat,del,eq,p,act,hv,hw,germ⟩ := h
  obtain ⟨_,_,ac,deleted⟩ := Affine.pullback (K:=K) (M:=N) (i:=i) (d₀:=d₀) (d:=d)
    (j:=j) (g₀:=g₀) (g:=g) c align aug bound flat compat del eq
  exact from_disk (G:=fun n => Base K ⊗[Cartan K] N n) (i:=j) (d₀:=g₀) (d:=g)
      (v:=both c ∘ v) (w:=both c ∘ w) (q:=q') (disk_presented align p)
      act ac deleted (lifting eq align hv hw) germ

#print axioms identify

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

