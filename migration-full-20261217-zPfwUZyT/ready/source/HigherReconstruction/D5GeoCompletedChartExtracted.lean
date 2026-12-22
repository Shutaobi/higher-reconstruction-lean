import HigherReconstruction.HADisk
import HigherReconstruction.D5GeoCompletedChartCorners
import HigherReconstruction.D5GeoCompletedChartLinear

/-! The comparison remembers the actual completed augmentation
and projectors in its image. Keep the module variables independent
of their presentations until all comparison maps have been formed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] (c : K)
    {S : Type u} [CommRing S] [Algebra S (Local.BaseRing c)]
    {Γ : Type u} [Ring Γ] [Algebra (Ambient K) Γ]
    {A E : Type u} [Ring A] [Algebra S A] [Ring E] [Algebra S E]
    {P : ℕ → Type u} [∀ n, AddCommGroup (P n)] [∀ n, Module S (P n)]
    (j : A →ₐ[S] E) (g₀ : E →ₗ[S] P 0) (g : ∀ n, P n →ₗ[S] P (n+1))
    (ins : Γ →+* Local.BaseRing c ⊗[S] A) (v : Option Moment.V → Γ)
local notation "R" => Local.BaseRing c

def markedComparison : Prop :=
  Completed (M:=P) R j g₀ g ∧
    OnColumns (c:=c) (g₀.baseChange R)
      (fun k => base R j (ins (v k))) (fun k => ↥(centralColumn (K:=K) v k))

#print axioms markedComparison

theorem markedComparison_of (p : Pointed (Ambient K) (timeMap c) ins)
    (idem : ∀ j, v j * v j = v j)
    (ac : Completed (M:=P) R j g₀ g)
    (reg : ∀ n, Time.Regular (Local.time c) (R ⊗[S] P n)) :
    markedComparison (P:=P) c j g₀ g ins v :=
  ⟨ac, commonColumns (Γ:=Γ) (A:=R ⊗[S] A) (P:=R ⊗[S] E) (Q:=R ⊗[S] P 0)
    (L:=R ⊗[S] P 1) c ins p (base R j) (g₀.baseChange R)
    ((g 0).baseChange R) v idem ac.1.inject ac.1.zero ac.1.one (reg 0) (reg 1)⟩

#print axioms markedComparison_of
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! Acyclicity of the literal twice-pulled-back original augmentation
and common marked columns in its t-cut. Only the original B-flat
sections and the original augmented exactness are needed; there is no
new exactness/regularity/column comparison assumed on either germ. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ E : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Ring E] [Algebra (Cartan K) E] [Algebra (Ambient K) E]
    [IsScalarTower (Cartan K) (Ambient K) E]
    [Algebra (Surface c) (Base K ⊗[Cartan K] Γ)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Γ)]
    [Algebra (Surface c) (Base K ⊗[Cartan K] E)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] E)]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (Cartan K) (M n)]
    [∀ n, Module (Ambient K) (M n)] [∀ n, IsScalarTower (Cartan K) (Ambient K) (M n)]
    [∀ n, Module (Surface c) (Base K ⊗[Cartan K] M n)]
    [∀ n, IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] M n)]
    (hΓ : OnCoordinates c Γ) (hE : OnCoordinates c E) (hM : ∀ n, OnCoordinates c (M n))
    (i : Γ →ₐ[Ambient K] E) (d₀ : E →ₗ[Ambient K] M 0)
    (d : ∀ n, M n →ₗ[Ambient K] M (n+1))
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "Z" => centralRing K

def coherent
    (v : Option Moment.V → Γ) : Prop :=
  let L := centralSquare c mark
  let bΓ := on_original c mark hΓ
  let bE := on_original c mark hE
  let bM := fun n => on_original c mark (hM n)
  let j := diskAugment L bΓ bE i
  let g₀ := diskRestriction L bE (bM 0) d₀
  let g := fun n => diskRestriction L (bM n) (bM (n+1)) (d n)
  markedComparison (S:=D) (Γ:=Γ) (A:=O ⊗[B] Γ) (E:=O ⊗[B] E)
    (P:=fun n => O ⊗[B] M n) c j g₀ g (originalSection c (Γ:=Γ)) v

#print axioms coherent

theorem coherent_of_acyclic
    (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (exact : Augmented (i.restrictScalars B).toLinearMap (d₀.restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (bound : Bounded M) (flat : ∀ n, Module.Flat B (M n)) :
    coherent (M:=M) c mark hΓ hE hM i d₀ d v := by
  letI := Affine.flat c
  let L := centralSquare c mark
  let bΓ := on_original c mark hΓ
  let bE := on_original c mark hE
  let bM := fun n => on_original c mark (hM n)
  let j := diskAugment L bΓ bE i
  let g₀ := diskRestriction L bE (bM 0) d₀
  let g := fun n => diskRestriction L (bM n) (bM (n+1)) (d n)
  have ac := completed_same_complex (M:=M) L bΓ bE i bM d₀ d R exact bound flat
  have reg (n : ℕ) : Time.Regular (Local.time c) (R ⊗[D] (O ⊗[B] M n)) := by
    letI := flat n
    exact Time.slots (c:=c) (M n) (Time.align (c:=c) (M n))
  exact markedComparison_of (S:=D) (Γ:=Γ) (A:=O ⊗[B] Γ) (E:=O ⊗[B] E)
    (P:=fun n => O ⊗[B] M n) c j g₀ g (originalSection c (Γ:=Γ)) v
    (actualPointed c mark hΓ) idem ac reg

#print axioms coherent_of_acyclic
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
