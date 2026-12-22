import HigherReconstruction.IETrace
import HigherReconstruction.GNComplete

/-!
# The actual pullback generator is reflexive, as is its nonfree column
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

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem DataOn.generator_reflexive {s : Symbols (Stable (Local.BaseRing c) M)}
    (h : DataOn s) : Module.IsReflexive (Local.BaseRing c) (Local.BaseRing c × M) := by
  obtain ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,germ⟩ := h
  letI := Affine.flat c
  have ac := Cech.twice (B:=(Cartan K)) (D:=(Surface c)) (M:=N) (i:=i) (d₀:=d₀) (d:=d)
      (j:=j) (g₀:=g₀) (g:=g) (Base K) aug bound terms compat (Local.BaseRing c)
  exact reflexive_germ (G:=fun n => Base K ⊗[Cartan K] N n) (i:=j) (d₀:=g₀) (d:=g) ac germ

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem DataOn.column_reflexive {s : Symbols (Stable (Local.BaseRing c) M)}
    (h : DataOn s) : Module.IsReflexive (Local.BaseRing c) M := by
  haveI := h.generator_reflexive
  exact Module.IsReflexive.of_split (LinearMap.inr (Local.BaseRing c) (Local.BaseRing c) M)
    (LinearMap.snd (Local.BaseRing c) (Local.BaseRing c) M) rfl

#print axioms DataOn.generator_reflexive
#print axioms DataOn.column_reflexive

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

