import HigherReconstruction.HHPrimitiveFinite
import HigherReconstruction.CompletedBarFiniteAdic
import HigherReconstruction.CompletedBarFiniteModuleJets
import HigherReconstruction.CompletedBarFiniteRingJets

/-!
# §4, Lemma 4.4: compatible primitives for genuine left-adic quotients

Only the left C-action is used. The actions in R (e.g. the two ends
of Aᵉ) must commute with this action; the two C-actions are *not*
identified. We retain the harmless zero stage V/I⁰V so indices agree
with the native adic completion. No continuity restriction on the bar
source and no finite-dimensionality of the word spaces is imposed.
-/

noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
  HigherReconstruction.Spine.Coefficients
  HigherReconstruction.CompletedBarAdicTower
  HigherReconstruction.CompletedBarFiniteAdic
  HigherReconstruction.CompletedBarFiniteModuleJets
  HigherReconstruction.CompletedBarFiniteRingJets
open scoped Pointwise

universe u
variable {k C R A : Type u} [Field k] [CommRing C] [Algebra k C] [Ring R] [Algebra k R]
  {g : A → ℤ} {u₀ : A}
  {V : Type u} [AddCommGroup V] [Module k V] [Module R V] [Module C V]
  [IsScalarTower k R V] [IsScalarTower k C V] [SMulCommClass R C V]

/-- The left filtration IⁿV is invariant for *all* bimodule actions. -/
def power (R V : Type u) [Ring R] [AddCommGroup V] [Module C V] [Module R V]
    [SMulCommClass R C V] (I : Ideal C) (n : ℕ) : Submodule R V where
  carrier := (ModulePower C V I n : Set V)
  zero_mem' := (ModulePower C V I n).zero_mem
  add_mem' := fun hx hy => (ModulePower C V I n).add_mem hx hy
  smul_mem' r v hv := by
    change r • v ∈ ModulePower C V I n
    change v ∈ I ^ n • (⊤ : Submodule C V) at hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro c hc x _
      rw [smul_comm]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · intro x y hx hy
      rw [smul_add]
      exact (ModulePower C V I n).add_mem hx hy

abbrev Jet (R V : Type u) [Ring R] [AddCommGroup V] [Module C V] [Module R V]
    [SMulCommClass R C V] (I : Ideal C) (n : ℕ) := V ⧸ power R V I n

variable (R V) (I : Ideal C)

def reduce (n : ℕ) : V →ₗ[R] Jet R V I n := (power R V I n).mkQ

theorem decreasing (n : ℕ) : power R V I (n+1) ≤ power R V I n :=
  fun _ hx => Submodule.pow_smul_top_le I V (Nat.le_succ n) hx

def down (n : ℕ) : Jet R V I (n+1) →ₗ[R] Jet R V I n :=
  Submodule.factor (decreasing R V I n)

theorem down_surj (n : ℕ) : Function.Surjective (down R V I n) :=
  Submodule.factor_surjective (decreasing R V I n)

theorem down_reduce (n : ℕ) (v : V) :
    down R V I n (reduce R V I (n+1) v) = reduce R V I n v := rfl

theorem finite_jet [IsNoetherianRing C] [Module.Finite C V] [FiniteDimensional k (C ⧸ I)]
    (n : ℕ) : FiniteDimensional k (Jet R V I n) := by
  letI : FiniteDimensional k (C ⧸ I ^ n) := finite_ring_jets I n
  exact finite_dimensional_module_quotient k C V I n

theorem finite_fibre [IsNoetherianRing C] [Module.Finite C V] [FiniteDimensional k (C ⧸ I)]
    (n : ℕ) : FiniteDimensional k (LinearMap.ker (down R V I n)) := by
  letI := finite_jet (k := k) R V I (n+1)
  exact FiniteDimensional.of_injective
    ((LinearMap.ker (down R V I n)).subtype.restrictScalars k)
    (Submodule.injective_subtype _)

/-- Build the coefficient completion from the actual adic tower rather
than postulating an inverse limit of the Hochschild cochains. -/
def adic [IsAdicComplete I V] : Adic k V (Jet R V I) where
  reduce n := (reduce R V I n).restrictScalars k
  step n := (down R V I n).restrictScalars k
  commutes := down_reduce R V I
  complete a ha := by
    let x : HigherReconstruction.CompletedBarAdicTower.Complete k C V I 0 :=
      ⟨a, ha⟩
    obtain ⟨v, hv⟩ := (native_of_bijective C V I).surjective (augmentationToAdic k C V I x)
    exact ⟨v, fun n => congrArg (fun y : AdicCompletion I V => y.val n) hv⟩
  separated v w h := (native_of_bijective C V I).injective (Subtype.ext (funext h))

variable {V R}

/-- Normalization descends from every jet. Pointwise lifting alone
does not define a linear cochain; Adic.hom_limit supplies linearity. -/
theorem cochain_limit {Vn : ℕ → Type u} [∀ n, AddCommGroup (Vn n)] [∀ n, Module k (Vn n)]
    (L : Adic k V Vn) (p : ℤ) (z : ∀ n, cochains k (Vn n) g u₀ p)
    (hz : ∀ n, post g u₀ p (L.step n) (z (n+1)) = z n) :
    ∃ h : cochains k V g u₀ p, ∀ n, post g u₀ p (L.reduce n) h = z n := by
  obtain ⟨φ, hφ⟩ := L.hom_limit (fun n => (z n).val) (fun n x =>
    LinearMap.congr_fun (congrArg Subtype.val (hz n)) x)
  have hn : φ ∈ cochains k V g u₀ p := by
    apply mem_cochains.mpr
    intro w hw
    exact L.separated _ _ fun n => by
      rw [map_zero, hφ, mem_cochains.mp (z n).property w hw]
  exact ⟨⟨φ, hn⟩, fun n => Subtype.ext (LinearMap.ext (hφ n))⟩

namespace Differential
variable (D : Differential k R g u₀)
variable {J : Type*} {Ext : J → Type*} {p : ℤ}

/-- All fields of the previous abstract Complete are now constructed on
normalized word cochains, with the actual successive quotient kernels. -/
def adicTower [IsNoetherianRing C] [Module.Finite C V] [IsAdicComplete I C]
    [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
    (cmp : D.SimpleComparison p Ext) :
    HigherReconstruction.Spine.Coefficients.Complete Ext (D.slice p V) := by
  letI : IsAdicComplete I V := finite_complete I V hI
  let L := adic (k := k) R V I
  refine {
    level := fun n => D.slice p (Jet R V I n)
    step := fun n => D.projection p (down R V I n) (down_surj R V I n)
    fibre := fun n => D.slice p (LinearMap.ker (down R V I n))
    identify := fun n => D.kernel p (down R V I n) (down_surj R V I n)
    first := ?_
    factors := ?_
    atLevel := fun n => D.map p (reduce R V I n)
    coherent := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
    complete := fun a ha => cochain_limit (g := g) (u₀ := u₀) L p a ha
    separated := ?_ }
  · letI := finite_jet (k := k) R V I 0
    exact D.finite_factors cmp _
  · intro n
    letI := finite_fibre (k := k) R V I n
    exact D.finite_factors cmp _
  · intro x y h
    apply Subtype.ext
    exact LinearMap.ext fun w => L.separated _ _ fun n =>
      LinearMap.congr_fun (congrArg Subtype.val (h n)) w

/-- Lemma 4.4 at total p+1. One may take V=M' at a Postnikov stage. -/
theorem adic_exact [IsNoetherianRing C] [Module.Finite C V] [IsAdicComplete I C]
    [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
    (cmp : D.SimpleComparison p Ext) (bound : ∀ i, Subsingleton (Ext i)) :
    (D.slice p V).Exact :=
  (D.adicTower I hI cmp).vanish bound

theorem adic_primitive [IsNoetherianRing C] [Module.Finite C V] [IsAdicComplete I C]
    [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
    (cmp : D.SimpleComparison p Ext) (bound : ∀ i, Subsingleton (Ext i))
    (z : cochains k V g u₀ (p+1)) (hz : D.d V (p+1) z = 0) :
    ∃ h : cochains k V g u₀ p, D.d V p h = z :=
  D.adic_exact (V := V) I hI cmp bound z hz

#print axioms power
#print axioms finite_jet
#print axioms finite_fibre
#print axioms adic
#print axioms cochain_limit
#print axioms adicTower
#print axioms adic_primitive
end Differential
end HigherReconstruction.HHPrimitive

