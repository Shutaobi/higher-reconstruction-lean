import HigherReconstruction.PeifferGeometricParameter
import HigherReconstruction.PeifferMatlisSocle
import Mathlib.RingTheory.Jacobson.Radical

/-! # The intrinsic finite part is H⁰_m(A), not merely parameter-torsion -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries IsLocalRing
universe u
variable {k A T : Type u} [Field k] [Ring A] [Algebra k A]
  [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T] {t : T} (ht : t ∈ maximalIdeal T)


theorem finite_nil (k : Type u) [Field k] {R V : Type u} [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [Module.Finite k V] (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    ∃ n : ℕ, ∀ x : V, Matlis.Killed (I^n) x := by
  classical
  let N (n : ℕ) : Submodule R V := I^n • ⊤
  let d (n : ℕ) := Module.finrank k ((N n).restrictScalars k)
  have h : ∃ j, ∃ n, d n = j := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec h
  have min : d n ≤ d (n+1) := hn.le.trans (Nat.find_min' h ⟨_,rfl⟩)
  have e : N (n+1) = I • N n := by
    dsimp [N]
    rw [pow_succ',Submodule.mul_smul]
  have le : N (n+1) ≤ N n := e.le.trans Submodule.smul_le_right
  have eq : (N (n+1)).restrictScalars k = (N n).restrictScalars k :=
    Submodule.eq_of_le_of_finrank_le le min
  have eq' : N (n+1) = N n := by
    ext x
    exact SetLike.ext_iff.mp eq x
  have noeth : IsNoetherian R V := isNoetherian_of_tower k inferInstance
  have zero : N n = ⊥ := by
    apply ((isNoetherian_def.mp noeth) (N n)).eq_bot_of_le_jacobson_smul
    rw [Ideal.jacobson_bot] at hI
    apply le_trans (eq'.symm.trans e).le
    exact Submodule.smul_le.mpr (fun _ ha _ hx => Submodule.smul_mem_smul (hI ha) hx)
  exact ⟨n,fun x a ha => (Submodule.eq_bot_iff _).mp zero (a • x)
    (Submodule.smul_mem_smul ha Submodule.mem_top)⟩

variable [IsNoetherianRing T] [Module.Finite T A]
  [Module.Finite k (A ⧸ fibre k A t)]

theorem kernel_killed :
    ∃ n : ℕ, ∀ x : A, (construct (k:=k) (A:=A) ht).chart.q x = 0 →
      Matlis.Killed ((maximalIdeal T)^n) x := by
  let F := (construct (k:=k) (A:=A) ht).chart
  let V : Submodule T A := {
    carrier := {x | F.q x = 0}
    zero_mem' := map_zero _
    add_mem' := fun {x y} hx hy => show F.q (x+y) = 0 by rw [map_add,hx,hy,zero_add]
    smul_mem' := fun c x hx => show F.q (c • x) = 0 by
      rw [Algebra.smul_def,map_mul,hx,mul_zero] }
  haveI : Module.Finite k V := F.small
  obtain ⟨n,hn⟩ := finite_nil k (V:=V) (maximalIdeal T) (maximalIdeal_le_jacobson ⊥)
  exact ⟨n,fun x hx a ha => congrArg Subtype.val (hn ⟨x,hx⟩ a ha)⟩

theorem kernel_iff (x : A) :
    (construct (k:=k) (A:=A) ht).chart.q x = 0 ↔
      ∃ n : ℕ, Matlis.Killed ((maximalIdeal T)^n) x := by
  constructor
  · obtain ⟨n,hn⟩ := kernel_killed (k:=k) (A:=A) ht
    exact fun hx => ⟨n,hn x hx⟩
  · rintro ⟨n,hn⟩
    exact (construct_kernel ht x).mpr ⟨n,hn _ (Ideal.pow_mem_pow ht n)⟩

#print axioms finite_nil
#print axioms kernel_iff
end HigherReconstruction.ResidueDual.Series

