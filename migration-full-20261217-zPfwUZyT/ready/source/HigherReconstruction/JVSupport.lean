import HigherReconstruction.JVArtin
import HigherReconstruction.PeifferCechAction

/-!
Support of the reduced coefficient module: a *lifted* parameter t suffices.
Work modulo the annihilator; using rad(t)=m in the ambient threefold would be false.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
open ResidueDual ResidueDual.Parameter IsLocalRing
universe u
variable {k R D : Type u} [Field k] [CommRing R] [Ring D] [Algebra k R]
  [Algebra k D] [Algebra R D] [IsScalarTower k R D]
  [Algebra (O k) D] [IsScalarTower k (O k) D]
  [IsLocalRing R] {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) D)
  {t : R} (e : algebraMap R D t = parameter k D)
set_option maxHeartbeats 520000
attribute [local instance 5] Cech.base Cech.tower

include b e in
theorem at_one :
    ∃ n : ℕ, ∀ c ∈ (maximalIdeal R)^n, ∃ d : D, algebraMap R D c = t • d := by
  letI : Module.Finite (O k) D := Module.Finite.of_basis b
  obtain ⟨n,hn⟩ := Cech.torsion (T:=R) (k:=k) (R:=D) (slot (k:=k) 1 1)
  refine ⟨n,fun c hc => ?_⟩
  have z : slot (k:=k) 1 (c • (1 : D)) = 0 :=
    (Cech.act_slot (k:=k) c 1 1).symm.trans (hn c hc)
  obtain ⟨d,hd⟩ := (slot_kernel b 1 _).mp z
  rw [Algebra.smul_def,mul_one,pow_one,←e,←Algebra.smul_def] at hd
  exact ⟨d,hd⟩

include b e in
theorem supported [IsNoetherianRing R] [Module.Finite R D] (ht : t ∈ maximalIdeal R) :
    (Module.annihilator R D ⊔ Ideal.span {t}).radical =
      (Module.annihilator R D ⊔ maximalIdeal R).radical := by
  refine le_antisymm (Ideal.radical_mono (sup_le_sup_left
    ((Ideal.span_singleton_le_iff_mem _).mpr ht) _)) ?_
  apply (Ideal.radical_isRadical _).radical_le_iff.mpr
  refine sup_le (le_sup_left.trans Ideal.le_radical) ?_
  obtain ⟨n,hn⟩ := at_one b e
  intro c hc
  obtain ⟨d,hd⟩ := hn (c^n) (Ideal.pow_mem_pow hc n)
  obtain ⟨j,hj⟩ := contract hd
  exact ⟨n*j,by rw [pow_mul]; exact hj⟩

#print axioms at_one
#print axioms supported
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
