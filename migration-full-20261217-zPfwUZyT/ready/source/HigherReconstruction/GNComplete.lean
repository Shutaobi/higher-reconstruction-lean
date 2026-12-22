import HigherReconstruction.GNFamily
import HigherReconstruction.GNOutcome

/-!
# MCM, the literal ordinary identification and its marked constancy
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
theorem before_deletion {s : Symbols (Stable (Local.BaseRing c) M)}
    (h : DataOn s) : Result c M ∧ AffineFamily s := by
  obtain ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,germ⟩ := h
  letI := Affine.flat c
  have ac := Cech.twice (B:=(Cartan K)) (D:=(Surface c)) (M:=N) (i:=i) (d₀:=d₀) (d:=d)
      (j:=j) (g₀:=g₀) (g:=g) (Base K) aug bound terms compat (Local.BaseRing c)
  have a := from_germ (G:=fun n => Base K ⊗[Cartan K] N n) (i:=j) (d₀:=g₀) (d:=g) ac germ
  exact ⟨a.2.2,action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,
    weaker (G:=fun n => Base K ⊗[Cartan K] N n) (i:=j) (d₀:=g₀) (d:=g) germ⟩

theorem after_deletion {s : Symbols (Stable (Local.BaseRing c) M)}
    (h : DataOn s) : Result c M ∧ Identified s :=
  ⟨(before_deletion h).1,identify (restrict (before_deletion h).2)⟩

theorem mcm_ordinary {d : K} {N : Type u} [AddCommGroup N] [Module (Local.BaseRing d) N]
    [Module K N] [IsScalarTower K (Local.BaseRing d) N]
    {s : Symbols (Stable (Local.BaseRing c) M)} {t : Symbols (Stable (Local.BaseRing d) N)}
    (h : DataOn s) (k : DataOn t) : Result c M ∧ Result d N ∧ Compared s t := by
  obtain ⟨a,f⟩ := after_deletion h
  obtain ⟨b,g⟩ := after_deletion k
  exact ⟨a,b,compare_models f g⟩

#print axioms before_deletion
#print axioms after_deletion
#print axioms mcm_ordinary

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

