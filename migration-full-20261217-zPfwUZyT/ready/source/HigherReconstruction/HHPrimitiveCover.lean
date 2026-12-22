import HigherReconstruction.HHPrimitiveAdic

/-!
# §4: the critical correction with actual coefficient quotients

Nothing is assumed about exactness on cocycles. A surjective coefficient
map suffices because its actual kernel is a finite C-module and receives
the same adic dévissage in total degree p+1. Exactly the *closed* top
cochains admit a lift which is itself closed.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
  HigherReconstruction.Spine.Coefficients HigherReconstruction.Spine.Critical
universe u
variable {k C R A V W : Type u} [Field k] [CommRing C] [Algebra k C] [Ring R]
  [Algebra k R] [Algebra C R] {g : A → ℤ} {u₀ : A}
  [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
  [Module C V] [IsScalarTower k C V] [IsScalarTower C R V]
  [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

namespace Differential
variable (D : Differential k R g u₀) {p : ℤ} (π : V →ₗ[R] W) (onto : Function.Surjective π)
  (I : Ideal C) [IsNoetherianRing C] [Module.Finite C V]
  [IsAdicComplete I C] [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
  {J : Type*} {Ext : J → Type*} (cmp : D.SimpleComparison p Ext)
  (bound : ∀ i, Subsingleton (Ext i))

/-- The kernel towers here are quotients of K by IⁿK, not kernels
of V/IⁿV → W/IⁿW. No interchange of kernels with completion is used. -/
def kernelTower :
    HigherReconstruction.Spine.Coefficients.Complete Ext (D.slice p (LinearMap.ker π)) := by
  let K := LinearMap.ker π
  letI : Module.Finite C K :=
    Module.Finite.of_injective (K.subtype.restrictScalars C) K.injective_subtype
  exact D.adicTower (V := K) I hI cmp

def actualCover : Cover (cochains k W g u₀ p) (cochains k W g u₀ (p+1)) (D.d W p) :=
  (D.kernelTower π I hI cmp).toCover (D.kernel p π onto) bound

include onto hI cmp bound in
theorem closed_lift_iff (z₀ : cochains k W g u₀ p) :
    D.d W p z₀ = 0 ↔ ∃ z : cochains k V g u₀ p,
      post g u₀ p (π.restrictScalars k) z = z₀ ∧ D.d V p z = 0 := by
  constructor
  · exact fun hz => (D.actualCover π onto I hI cmp bound).lift z₀ hz
  · rintro ⟨z,rfl,hz⟩
    rw [← D.naturality p π, hz, map_zero]


section Product
variable {ι : Type u} {F : ι → Type u}
  [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
  [∀ i, Module R (F i)] [∀ i, IsScalarTower k R (F i)]

/-- Assemble prescribed cochains in the labelled simple coordinates;
no choice of representatives modulo a differential is made. -/
def assemble (z : ∀ i, cochains k (F i) g u₀ p) :
    cochains k (∀ i, F i) g u₀ p :=
  ⟨LinearMap.pi (fun i => (z i).val), mem_cochains.mpr fun w hw =>
    funext fun i => mem_cochains.mp (z i).property w hw⟩

theorem assemble_closed_iff (z : ∀ i, cochains k (F i) g u₀ p) :
    D.d (∀ i, F i) p (assemble z) = 0 ↔ ∀ i, D.d (F i) p (z i) = 0 := by
  have comm : ∀ i, post g u₀ (p+1) ((LinearMap.proj i : (∀ j, F j) →ₗ[R] F i).restrictScalars k)
      (D.d (∀ j, F j) p (assemble z)) = D.d (F i) p (z i) :=
    fun i => D.naturality p (LinearMap.proj i) (assemble z)
  constructor
  · intro hz i
    rw [← comm i, hz, map_zero]
  · intro hz
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val ((comm i).trans (hz i))) w

include hI cmp bound in
/-- In the application ι is finite and the product is the semisimple top.
The coefficient map needs to be jointly onto, not just componentwise onto. -/
theorem lift_components (ρ : V →ₗ[R] (∀ i, F i)) (ontoρ : Function.Surjective ρ)
    (z : ∀ i, cochains k (F i) g u₀ p) (hz : ∀ i, D.d (F i) p (z i) = 0) :
    ∃ x : cochains k V g u₀ p, D.d V p x = 0 ∧
      ∀ i w, ρ (x.val w) i = (z i).val w := by
  obtain ⟨x, hx, hd⟩ := (D.closed_lift_iff ρ ontoρ I hI cmp bound (assemble z)).mp
    ((D.assemble_closed_iff z).mpr hz)
  exact ⟨x, hd, fun i w => congrFun (LinearMap.congr_fun (congrArg Subtype.val hx) w) i⟩

#print axioms assemble_closed_iff
#print axioms lift_components
end Product

#print axioms kernelTower
#print axioms actualCover
#print axioms closed_lift_iff
end Differential
end HigherReconstruction.HHPrimitive

