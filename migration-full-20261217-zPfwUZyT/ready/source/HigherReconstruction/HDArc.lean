import HigherReconstruction.HDAbstract
import HigherReconstruction.HDAffine
import HigherReconstruction.HDChart
import HigherReconstruction.HASpecial

/-!
# Exact marked identification on the algebraic arc and its formal completion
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
set_option maxHeartbeats 10000000


open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

attribute [local instance] Fibre.MF.scalars
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

variable [Algebra (Cartan K) (Base K)]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Cartan K) Λ] [Algebra (Cartan K) E]
    [Algebra (Surface c) (Specialized K Λ)] [Algebra (Surface c) (Specialized K E)]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module (Cartan K) (N n)]
    [∀ n, Module (Surface c) (Base K ⊗[Cartan K] N n)]
    {j : Specialized K Λ →ₐ[Surface c] Specialized K E}
    {g₀ : Specialized K E →ₗ[Surface c] (Base K ⊗[Cartan K] N 0)}
    {g : ∀ n, (Base K ⊗[Cartan K] N n) →ₗ[Surface c] (Base K ⊗[Cartan K] N (n+1))}
    {T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    {U : Model c M} {q : U.actualCut}
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]


theorem arc_wires (U : Model c M) (q : U.actualCut)
    (ac : Completed (M:=fun n => Base K ⊗[Cartan K] N n) (Local.BaseRing c) j g₀ g)
    (terms : ∀ n, Module.Flat (Cartan K) (N n)) (a : ∀ n, Time.Aligned c (N n))
    (germ : ProperGerm (G:=fun n => Base K ⊗[Cartan K] N n) j g₀ g (both c ∘ T.E) (both c ∘ T.X) s)
    (surface : OnColumns (K:=K) (c:=c) (g₀.baseChange (Local.BaseRing c))
      (fun i => base (Local.BaseRing c) j (both c (T.E i))) A) : Wired s U q A := by
  have fr := frames (R:=Cartan K) (A:=Λ) (B:=GermTensor c (Specialized K Λ)) T ((inc (Surface c) (Local.BaseRing c) (Specialized K Λ)).toRingHom.comp
      (inc (Cartan K) (Base K) Λ).toRingHom)
  exact completed_wires (K:=K) (c:=c) (M:=M) (A:=A) (s:=s)
    (Λ:=Specialized K Λ) (E:=Specialized K E) (G:=fun n => Base K ⊗[Cartan K] N n)
    (i:=j) (d₀:=g₀) (d:=g) (v:=both c ∘ T.E) (w:=both c ∘ T.X)
    U q ac germ fr.1 fr.2 (Time.actual_cut (N:=N) (j:=j) (g₀:=g₀) (g:=g) ac terms a) surface

#print axioms arc_wires

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

