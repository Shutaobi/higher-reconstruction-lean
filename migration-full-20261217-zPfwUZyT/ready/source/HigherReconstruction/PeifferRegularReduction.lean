import HigherReconstruction.PeifferExtCyclic
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Jacobson.Ideal

/-! # The single-coordinate reduction for a regular formal variable
The parameter is required to be regular in B and in its Jacobson radical.
The special fibre is identified by an algebra projection back to R. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {R B M N : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

structure Variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] where
  x : B
  rho : B →ₐ[R] R
  regular : Function.Injective (fun y : B => x * y)
  jac : x ∈ Ideal.jacobson (⊥ : Ideal B)
  ker : ∀ b, rho b = 0 ↔ x ∣ b

namespace Variable
variable (d : Variable R B)

abbrev Reg (M : Type u) [AddCommGroup M] [Module B M] : Prop :=
  Function.Injective (fun m : M => d.x • m)

abbrev multiples (M : Type u) [AddCommGroup M] [Module B M] : Submodule B M :=
  LinearMap.range (d.x • (LinearMap.id : M →ₗ[B] M))

abbrev Red (M : Type u) [AddCommGroup M] [Module B M] := M ⧸ d.multiples M

abbrev π (M : Type u) [AddCommGroup M] [Module B M] : M →ₗ[B] d.Red M :=
  (d.multiples M).mkQ

theorem onto (M : Type u) [AddCommGroup M] [Module B M] : Function.Surjective (d.π M) :=
  Submodule.mkQ_surjective _

theorem zero (m : M) : d.π M m = 0 ↔ ∃ y : M, d.x • y = m :=
  Submodule.Quotient.mk_eq_zero _

theorem killed (z : d.Red M) : d.x • z = 0 := by
  obtain ⟨m,rfl⟩ := d.onto M z
  rw [← map_smul]
  exact (d.zero _).mpr ⟨m,rfl⟩

def map (p : M →ₗ[B] N) : d.Red M →ₗ[B] d.Red N :=
  (d.multiples M).liftQ ((d.π N).comp p) (by
    rintro _ ⟨z,rfl⟩
    change d.π N (p (d.x • z)) = 0
    rw [map_smul,map_smul,killed])

theorem map_mk (p : M →ₗ[B] N) (m : M) :
    d.map p (d.π M m) = d.π N (p m) := rfl

theorem map_onto (p : M →ₗ[B] N) (surj : Function.Surjective p) :
    Function.Surjective (d.map p) := by
  intro y
  obtain ⟨n,rfl⟩ := d.onto N y
  obtain ⟨m,rfl⟩ := surj n
  exact ⟨d.π M m,rfl⟩

theorem map_mono (p : M →ₗ[B] N) (reg : d.Reg N) :
    Function.Injective (d.map (LinearMap.ker p).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨m,rfl⟩ := d.onto _ z
  rw [map_mk] at hz
  obtain ⟨y,e⟩ := (d.zero _).mp hz
  have g : p y = 0 := reg (by
    change d.x • p y = d.x • (0:N)
    rw [← map_smul,e,smul_zero]
    exact m.property)
  exact (d.zero _).mpr ⟨⟨y,g⟩,Subtype.ext e⟩

theorem map_exact (p : M →ₗ[B] N) (surj : Function.Surjective p)
    (z : d.Red M) : d.map p z = 0 ↔ ∃ w, d.map (LinearMap.ker p).subtype w = z := by
  constructor
  · intro hz
    obtain ⟨m,rfl⟩ := d.onto M z
    obtain ⟨y,e⟩ := (d.zero _).mp hz
    obtain ⟨x,rfl⟩ := surj y
    let u : LinearMap.ker p := ⟨m-d.x • x,by
      rw [LinearMap.mem_ker,map_sub,map_smul,e,sub_self]⟩
    refine ⟨d.π _ u,?_⟩
    change d.π M (m-d.x • x) = d.π M m
    rw [map_sub,map_smul,killed,sub_zero]
  · rintro ⟨w,rfl⟩
    obtain ⟨m,rfl⟩ := d.onto _ w
    rw [map_mk,map_mk]
    exact (congrArg (d.π N) m.property).trans (map_zero _)

#print axioms map_mono
#print axioms map_exact
end Variable
end HigherReconstruction.FiniteQuotient

