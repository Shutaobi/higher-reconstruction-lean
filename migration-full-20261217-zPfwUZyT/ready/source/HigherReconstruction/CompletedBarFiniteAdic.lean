import HigherReconstruction.CompletedBarAdicTower
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# A finite module is adically complete in the actual §6.1 setting

The algebraic lifting argument for precompleteness is explicit:
lift one starting term and every successive difference along a
surjective linear map. The Hausdorff property is the genuine
mathlib Krull intersection theorem for finite modules over a
Noetherian base and an ideal in the Jacobson radical.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarFiniteAdic

open scoped Pointwise

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- An ideal power times a finite coordinate module consists of the
tuples with every coordinate in the ideal power. -/
theorem mem_fin_free_iff {F : Type*} [Fintype F] (J : Ideal R) (x : F → R) :
    x ∈ (J • ⊤ : Submodule R (F → R)) ↔ ∀ i, x i ∈ J := by
  classical
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr x _ i
      exact J.mul_mem_right (x i) hr
    · intro u v hu hv i
      exact J.add_mem (hu i) (hv i)
  · intro hx
    have h : (∑ i, x i • (Pi.single i (1:R) : F → R)) = x := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
    rw [← h]
    exact (J • (⊤ : Submodule R (F → R))).sum_mem fun i _ =>
      Submodule.smul_mem_smul (hx i) Submodule.mem_top

theorem precomplete_fin_free (F : Type*) [Fintype F] [IsPrecomplete I R] :
    IsPrecomplete I (F → R) := by
  constructor
  intro x hx
  have hc (i : F) : ∀ {m n : ℕ}, m ≤ n →
      x m i ≡ x n i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro m n h
    have he := (mem_fin_free_iff (I ^ m) (x m-x n)).mp (SModEq.sub_mem.mp (hx h)) i
    exact SModEq.sub_mem.mpr (by simpa using he)
  have hL (i : F) : ∃ y : R, ∀ n,
      x n i ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] :=
    IsPrecomplete.prec (I:=I) (M:=R) inferInstance (hc i)
  choose y hy using hL
  refine ⟨y, fun n => SModEq.sub_mem.mpr ((mem_fin_free_iff (I ^ n) (x n-y)).mpr ?_)⟩
  intro i
  simpa using SModEq.sub_mem.mp (hy i n)

section Surjection

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
variable (f : A →ₗ[R] B) (hf : Function.Surjective f)
include f hf

theorem map_power (n : ℕ) :
    (I ^ n • (⊤ : Submodule R A)).map f = I ^ n • (⊤ : Submodule R B) := by
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hf]

/-- Lift a Cauchy sequence by lifting its consecutive differences,
not by independently choosing arbitrary representatives. -/
theorem lift_cauchy (x : ℕ → B)
    (hx : ∀ {m n : ℕ}, m ≤ n → x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule R B)]) :
    ∃ y : ℕ → A, (∀ n, f (y n) = x n) ∧
      ∀ {m n : ℕ}, m ≤ n → y m ≡ y n [SMOD (I ^ m • ⊤ : Submodule R A)] := by
  obtain ⟨y₀,hy₀⟩ := hf (x 0)
  have hd (n : ℕ) : ∃ a, a ∈ (I ^ n • ⊤ : Submodule R A) ∧ f a = x (n+1)-x n := by
    apply Submodule.mem_map.mp
    rw [map_power I f hf]
    exact SModEq.sub_mem.mp (hx (Nat.le_succ n)).symm
  choose a ha using hd
  let y : ℕ → A := fun n => Nat.rec y₀ (fun i z => z+a i) n
  have hy (n : ℕ) : f (y n) = x n := by
    induction n with
    | zero => exact hy₀
    | succ n ih =>
      change f (y n+a n) = x (n+1)
      rw [map_add,ih,(ha n).2,add_sub_cancel]
  have hadj (n : ℕ) : y n ≡ y (n+1) [SMOD (I ^ n • ⊤ : Submodule R A)] := by
    apply SModEq.sub_mem.mpr
    change y n - (y n + a n) ∈ I ^ n • (⊤ : Submodule R A)
    rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    exact (I ^ n • (⊤ : Submodule R A)).neg_mem (ha n).1
  refine ⟨y,hy,?_⟩
  intro m n h
  induction h with
  | refl => exact SModEq.refl _
  | @step n hm ih => exact ih.trans (SModEq.mono (Submodule.pow_smul_top_le I A hm) (hadj n))

/-- Precompleteness for the induced I-adic filtration descends along
a surjective module map. -/
theorem precomplete_of_surj [IsPrecomplete I A] : IsPrecomplete I B := by
  constructor
  intro x hx
  obtain ⟨y,hy,hyc⟩ := lift_cauchy I f hf x hx
  obtain ⟨a,ha⟩ := IsPrecomplete.prec (I:=I) (M:=A) inferInstance hyc
  refine ⟨f a,fun n => SModEq.sub_mem.mpr ?_⟩
  rw [← hy n,← map_sub,← map_power I f hf n]
  exact Submodule.mem_map_of_mem (SModEq.sub_mem.mp (ha n))

end Surjection

theorem finite_precomplete (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsPrecomplete I R] : IsPrecomplete I M := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R M
  letI : IsPrecomplete I (Fin n → R) := precomplete_fin_free I (Fin n)
  exact precomplete_of_surj I f hf

/-- The manuscript's ordinary completeness consequence, with the
actual ideal-in-Jacobson hypothesis exposed. -/
theorem finite_complete (M : Type*) [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete I R]
    (hI : I ≤ Ideal.jacobson ⊥) : IsAdicComplete I M := by
  letI : IsHausdorff I M := IsHausdorff.of_le_jacobson I M hI
  letI : IsPrecomplete I M := finite_precomplete I M
  exact ⟨⟩



theorem finite_complete_maximal (M : Type*) [IsLocalRing R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    IsAdicComplete (IsLocalRing.maximalIdeal R) M :=
  finite_complete (IsLocalRing.maximalIdeal R) M (IsLocalRing.maximalIdeal_le_jacobson _)

section ActualBar

open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower

universe v

variable (k R N : Type v) [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [IsNoetherianRing R] [Module.Finite R N]
variable (J : Ideal R) [IsAdicComplete J R] (hJ : J ≤ Ideal.jacobson ⊥)

/-- Actual comparison augmentation using only finite N and the
complete Noetherian base. -/
def finiteCompletedAug : Complete k R N J 1 →ₗ[k] N :=
  letI := finite_complete J N hJ
  completedAug k R N J

theorem finite_completedAug_d (x : Term k R N 1) :
    finiteCompletedAug k R N J hJ (CompletedBarAdicTower.compare k R N J 1 x) = D k R N 0 x := by
  letI := finite_complete J N hJ
  exact compare_augmentation_square k R N J x

theorem finite_completedAug_exact :
    Function.Exact ((adicTower k R N J).dLimit 1) (finiteCompletedAug k R N J hJ) := by
  letI := finite_complete J N hJ
  exact completedAug_exact k R N J

end ActualBar

#print axioms mem_fin_free_iff
#print axioms precomplete_fin_free
#print axioms lift_cauchy
#print axioms precomplete_of_surj
#print axioms finite_precomplete
#print axioms finite_complete
#print axioms finite_complete_maximal
#print axioms finite_completedAug_d
#print axioms finite_completedAug_exact

end HigherReconstruction.CompletedBarFiniteAdic
