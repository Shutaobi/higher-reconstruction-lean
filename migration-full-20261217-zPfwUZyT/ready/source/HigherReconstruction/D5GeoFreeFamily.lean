import HigherReconstruction.D5GeoFreeGerm
/-! The actual affine presentation supplies the complete frame, via
both the Cartan and the completed base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel
namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

theorem no_free_family {s : Symbols (Stable (Local.BaseRing c) M)}
    (h : DataOn s) : IsEmpty (Corner (Local.BaseRing c) M) := by
  obtain ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,terms,compat,univ,act,germ⟩ := h
  letI := Affine.flat c
  have ac := Cech.twice (B:=(Cartan K)) (D:=(Surface c)) (M:=N) (i:=i) (d₀:=d₀) (d:=d)
      (j:=j) (g₀:=g₀) (g:=g) (Base K) aug bound terms compat (Local.BaseRing c)
  apply no_free_germ (G:=fun n => Base K ⊗[Cartan K] N n) (i:=j) (d₀:=g₀) (d:=g) ac germ
  have eq := congrArg (both c : Λ → GermTensor c (Specialized K Λ)) T.one
  simp only [both,TensorProduct.tmul_add] at eq
  exact eq

end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
