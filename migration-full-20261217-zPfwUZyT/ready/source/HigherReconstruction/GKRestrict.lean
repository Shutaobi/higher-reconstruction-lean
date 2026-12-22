import HigherReconstruction.GKDescend
import HigherReconstruction.GKFamily
import HigherReconstruction.GJOrdinary

/-!
# From undeleted affine geometry to the canonical marked ordinary comparison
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

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
/-- Delete the affine node *before* specializing. Its two-sided ideal
is literal, and the induced disk quotient carries the central action
by surjectivity. No independent identification of its generators. -/
theorem restrict {s : Symbols (Stable (Local.BaseRing c) M)} (h : AffineFamily s) :
    Realized s := by
  obtain ⟨action,align,Λ,E,rΛ,rE,aΛ,aE,N,nAdd,nMod,sΛ,sE,sN,
    i,d₀,d,j,g₀,g,T,aug,bound,flat,compat,univ,act,germ⟩ := h
  let A := Extending.DeleteAt (T.E none)
  let q : Λ →ₐ[Cartan K] A := Extending.out (Cartan K) (T.E none)
  have cut : QuotientBy q (T.E none) := Extending.at_none T
  obtain ⟨sA,q',eq,actA⟩ := induced (base (Base K) q) (Delete.tensor (Base K) cut).onto act
  letI : Algebra K (GermTensor c (Specialized K A)) :=
    Algebra.compHom _ (algebraMap K (Local.BaseRing c))
  letI : IsScalarTower K (Local.BaseRing c) (GermTensor c (Specialized K A)) :=
    IsScalarTower.of_algebraMap_eq (R:=K) (S:=Local.BaseRing c)
      (A:=GermTensor c (Specialized K A)) (fun _ => rfl)
  exact ⟨action,align,Λ,E,A,rΛ,rE,inferInstance,aΛ,aE,inferInstance,N,nAdd,nMod,sΛ,sE,sN,
    sA,inferInstance,inferInstance,i,d₀,d,j,g₀,g,q,q',Extending.erase cut,T.E,T.X,
    aug,bound,flat,compat,cut,eq,Extending.deleted cut univ,actA,fun _ => rfl,fun _ => rfl,germ⟩

theorem affine_ordinary {d : K} {N : Type u} [AddCommGroup N] [Module (Local.BaseRing d) N]
    [Module K N] [IsScalarTower K (Local.BaseRing d) N]
    {s : Symbols (Stable (Local.BaseRing c) M)} {t : Symbols (Stable (Local.BaseRing d) N)}
    (h : AffineFamily s) (k : AffineFamily t) : Compared s t :=
  ordinary_family (restrict h) (restrict k)

#print axioms restrict
#print axioms affine_ordinary

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

