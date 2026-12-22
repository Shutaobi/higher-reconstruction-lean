import HigherReconstruction.D5GeoCompletedChartReadProduct
import HigherReconstruction.D5GeoCompletedChartTwice
import HigherReconstruction.D5GeoCechOnColumns

/-! Keep the marked section map together with its image formula. The
corner restriction and the t-kernel refer to this exact pair. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 900000
variable {R S A Γ : Type u} [CommRing R] [CommRing S]
    [Ring A] [Algebra R A] [Ring Γ]

structure Pointed (U : Type u) [CommRing U] [Algebra U S] [Algebra U Γ]
    (f : Time.FibreMap R S) (ins : Γ →+* A) where
  reduction : Time.MarkedSpecialization (Γ:=A) (Δ:=S ⊗[U] Γ) f
  original : ∀ x, reduction.red (ins x) = (1:S) ⊗ₜ[U] x

variable {U : Type u} [CommRing U] [Algebra U S] [Algebra U Γ]

def pointedFromLinear [Algebra R S] (f : Time.FibreMap R S) (hf : algebraMap R S = f.q)
    (ins : Γ →+* A) (e : S ⊗[R] A ≃ₗ[S] S ⊗[U] Γ)
    (ho : ∀ x, e ((1:S) ⊗ₜ[R] ins x) = (1:S) ⊗ₜ[U] x) :
    Pointed U f ins :=
  ⟨fromLinear f ins e hf ho,fromLinear_original f hf ins e ho⟩

variable {f : Time.FibreMap R S} {ins : Γ →+* A} (p : Pointed U f ins)

theorem Pointed.red_corner (a b : Γ) (x : A) :
    p.reduction.red (ins a * x * ins b) =
      ((1:S) ⊗ₜ[U] a) * p.reduction.red x * ((1:S) ⊗ₜ[U] b) := by
  rw [map_mul,map_mul,p.original,p.original]

theorem Pointed.corner_onto (a b : Γ) (ha : a*a=a) (hb : b*b=b) :
    Function.Surjective (p.reduction.columnMap (ins a) (ins b)) :=
  p.reduction.column_onto (ins a) (ins b) (by rw [←map_mul,ha]) (by rw [←map_mul,hb])

theorem Pointed.corner_kernel (a b : Γ) (ha : a*a=a) (hb : b*b=b)
    (x : Time.fixed (R:=R) (ins a) (ins b)) :
    p.reduction.columnMap (ins a) (ins b) x = 0 ↔ ∃ y, f.t • y = x :=
  p.reduction.column_kernel (ins a) (ins b) (by rw [←map_mul,ha]) (by rw [←map_mul,hb]) x

#print axioms pointedFromLinear
#print axioms Pointed.red_corner
#print axioms Pointed.corner_onto
#print axioms Pointed.corner_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! The actual multiplicative readout for the selected projector. For
every pair of original idempotents it lies on the same two-sided corner;
the map on that corner is onto, with kernel exactly the t-multiples. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 6000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Algebra (Surface c) (Base K ⊗[Cartan K] Γ)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Γ)]
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "Z" => centralRing K
local notation "W" => (R ⊗[D] (O ⊗[B] Γ))
local notation "F" => (Z ⊗[Ambient K] Γ)

def originalSection : Γ →+* W :=
  (Algebra.TensorProduct.includeRight.toRingHom).comp
    Algebra.TensorProduct.includeRight.toRingHom

#print axioms originalSection

def actualPointed (mark : algebraMap B O = parameter c) (h : OnCoordinates c Γ) :
    Pointed («R»:=Local.BaseRing c) (S:=centralRing K) (A:=W) (Γ:=Γ) (Ambient K) (timeMap c) (originalSection c (Γ:=Γ)) :=
  pointedFromLinear («R»:=Local.BaseRing c) (S:=centralRing K) (U:=Ambient K) (A:=W) (Γ:=Γ) (timeMap c) rfl (originalSection c (Γ:=Γ))
    (completedCut c mark h) (completedCut_original c mark h)

#print axioms actualPointed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! The same pair of idempotents in one c-INDEPENDENT central algebra
computes the columns of the actual completed Čech kernel. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open Moment.Transfer.GeometryMap.Reduction
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 6000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] {Γ : Type u} [Ring Γ] [Algebra (Ambient K) Γ]
local notation "Z" => centralRing K
local notation "F" => (Z ⊗[Ambient K] Γ)

def centralColumn (v : Option Moment.V → Γ) (j : Moment.V) : Submodule Z F :=
  Time.fixed («R»:=centralRing K) ((1:Z) ⊗ₜ[Ambient K] v (some j)) ((1:Z) ⊗ₜ[Ambient K] v none)

#print axioms centralColumn

section
variable [CharZero K] (c : K) {A : Type u} [Ring A] [Algebra (Local.BaseRing c) A]
    {P Q L : Type u} [Ring P] [Algebra (Local.BaseRing c) P] [AddCommGroup Q] [Module (Local.BaseRing c) Q]
    [AddCommGroup L] [Module (Local.BaseRing c) L]
local notation "R" => Local.BaseRing c
theorem commonColumns (ins : Γ →+* A) (p : Pointed (Ambient K) (timeMap c) ins)
    (i : A →ₐ[R] P) (d : P →ₗ[R] Q)
    (g : Q →ₗ[R] L) (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (inj : Function.Injective i) (h₀ : Function.Exact i.toLinearMap d)
    (h₁ : Function.Exact d g) (rq : Time.Regular (Local.time c) Q) (rl : Time.Regular (Local.time c) L) :
    OnColumns (c:=c) d (fun j => i (ins (v j)))
      (fun j => ↥(centralColumn (K:=K) v j)) := by
  apply onColumns_of_reduction p.reduction i d g
    (fun j => ins (v j)) (fun j => by rw [←map_mul,idem])
    (fun j => ↥(centralColumn (K:=K) v j)) inj h₀ h₁ rq rl
  intro j
  rw [p.original,p.original]
  exact ⟨LinearEquiv.refl Z _⟩
end

#print axioms commonColumns
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
