import HigherReconstruction.D5GeoCompletedChartMarked
import HigherReconstruction.HDFibre

/-!
§8.2. From the *same* native augmentation and its proper germ to
SurfaceData with its own, not yet identified, marked columns.
'ProperGerm' is precisely the completed geometry still needed here;
neither a second set of columns nor a chosen McKay comparison is an input.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open Affine.ChartLift
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
universe u
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 12000

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = Affine.parameter c)
    {Γ E : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Ring E] [Algebra (Cartan K) E] [Algebra (Ambient K) E]
    [IsScalarTower (Cartan K) (Ambient K) E]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module (Cartan K) (N n)]
    [∀ n, Module (Ambient K) (N n)] [∀ n, IsScalarTower (Cartan K) (Ambient K) (N n)]
    (hΓ : OnFamily (K:=K) Γ) (hE : OnFamily (K:=K) E) (hN : ∀ n, OnFamily (K:=K) (N n))
    (i : Γ →ₐ[Ambient K] E) (d₀ : E →ₗ[Ambient K] N 0)
    (d : ∀ n, N n →ₗ[Ambient K] N (n+1))
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    (s : Symbols (Stable (Local.BaseRing c) M))
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c

def OriginalGerm : Prop :=
  letI := familyAlgebra c mark hΓ
  letI := familyTower c mark hΓ
  letI := familyAlgebra c mark hE
  letI := familyTower c mark hE
  letI : ∀ n, Module D (O ⊗[B] N n) := fun n => diskModule c mark (hN n)
  letI : ∀ n, IsScalarTower O D (O ⊗[B] N n) := fun n => diskTower c mark (hN n)
  let L := centralSquare c mark
  let bΓ := on_original c mark (familyCoordinates c mark hΓ)
  let bE := on_original c mark (familyCoordinates c mark hE)
  let bN := fun n => on_original c mark (diskCoordinates c mark (hN n))
  let j := diskAugment L bΓ bE i
  let g₀ := diskRestriction L bE (bN 0) d₀
  let g := fun n => diskRestriction L (bN n) (bN (n+1)) (d n)
  ProperGerm (G:=fun n => O ⊗[B] N n) j g₀ g (both c ∘ T.E) (both c ∘ T.X) s

theorem surface_of_original
    (univ : Extending.Universal T)
    (proper : OriginalGerm (N:=N) c mark hΓ hE hN i d₀ d T s)
    (ac : Augmented (i.restrictScalars B).toLinearMap (d₀.restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (bound : Bounded N) (flat : ∀ n, Module.Flat B (N n)) :
    SurfaceData s (fun k => ↥(centralColumn (K:=K) T.E k)) := by
  letI := familyAlgebra c mark hΓ
  letI := familyTower c mark hΓ
  letI := familyAlgebra c mark hE
  letI := familyTower c mark hE
  letI : ∀ n, Module D (O ⊗[B] N n) := fun n => diskModule c mark (hN n)
  letI : ∀ n, IsScalarTower O D (O ⊗[B] N n) := fun n => diskTower c mark (hN n)
  let L := centralSquare c mark
  let bΓ := on_original c mark (familyCoordinates c mark hΓ)
  let bE := on_original c mark (familyCoordinates c mark hE)
  let bN := fun n => on_original c mark (diskCoordinates c mark (hN n))
  let j := diskAugment L bΓ bE i
  let g₀ := diskRestriction L bE (bN 0) d₀
  let g := fun n => diskRestriction L (bN n) (bN (n+1)) (d n)
  have idem (k : Option V) : T.E k * T.E k = T.E k := by rw [T.ortho,if_pos rfl]
  have cmp := coherent_of_acyclic (M:=N) c mark (familyCoordinates c mark hΓ)
    (familyCoordinates c mark hE) (fun n => diskCoordinates c mark (hN n))
    i d₀ d T.E idem ac bound flat
  have disk : DiskAction c (Specialized K Γ) :=
    fun a => (IsScalarTower.algebraMap_apply O D (Specialized K Γ) a).symm
  refine ⟨inferInstance,mark,Γ,E,inferInstance,inferInstance,inferInstance,inferInstance,
    N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    i.restrictScalars B,d₀.restrictScalars B,(fun n => (d n).restrictScalars B),j,g₀,g,T,
    ac,bound,flat,same_complex L bΓ bE i bN d₀ d,univ,disk,proper,?_,cmp.2⟩
  exact fun n => Time.align (c:=c) (N n)

#print axioms OriginalGerm
#print axioms surface_of_original
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
