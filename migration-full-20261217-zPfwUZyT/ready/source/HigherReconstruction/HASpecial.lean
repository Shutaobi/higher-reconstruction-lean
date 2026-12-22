import HigherReconstruction.HACentral
import HigherReconstruction.HADisk
import HigherReconstruction.D5GeoComparison
import HigherReconstruction.D5GeoDualSections

/-!
# Exact central restriction on the completed Cartan pullback, using only the scalar tower
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open GenericDoubleRoot Affine Singular
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
set_option synthInstance.maxHeartbeats 850000
set_option maxHeartbeats 2200000



variable [Algebra (Cartan K) (Base K)]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module (Cartan K) (N n)]
    [∀ n, Module (Surface c) (Base K ⊗[Cartan K] N n)]
    {j : Λ →ₐ[Surface c] E}
    {g₀ : E →ₗ[Surface c] (Base K ⊗[Cartan K] N 0)}
    {g : ∀ n, (Base K ⊗[Cartan K] N n) →ₗ[Surface c] (Base K ⊗[Cartan K] N (n+1))}

theorem actual_cut
    (ac : Completed (M:=fun n => Base K ⊗[Cartan K] N n) (Local.BaseRing c) j g₀ g)
    (terms : ∀ n, Module.Flat (Cartan K) (N n)) (a : ∀ n, Aligned c (N n)) :
    Central (N:=fun n => Local.BaseRing c ⊗[Surface c] (Base K ⊗[Cartan K] N n))
      (Local.time c) (base (Local.BaseRing c) j).range.val.toLinearMap
      (g₀.baseChange (Local.BaseRing c)) (fun n => (g n).baseChange (Local.BaseRing c)) := by
  letI := terms
  apply central (sections (retyped ac))
  exact fun n => slots _ (a n)

theorem from_tower
    [∀ n, IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] N n)]
    (ac : Completed (M:=fun n => Base K ⊗[Cartan K] N n) (Local.BaseRing c) j g₀ g)
    (terms : ∀ n, Module.Flat (Cartan K) (N n)) :
    Central (N:=fun n => Local.BaseRing c ⊗[Surface c] (Base K ⊗[Cartan K] N n))
      (Local.time c) (base (Local.BaseRing c) j).range.val.toLinearMap
      (g₀.baseChange (Local.BaseRing c)) (fun n => (g n).baseChange (Local.BaseRing c)) :=
  actual_cut (N:=N) (j:=j) (g₀:=g₀) (g:=g) ac terms (fun n => align (N n))

#print axioms actual_cut
#print axioms from_tower

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

