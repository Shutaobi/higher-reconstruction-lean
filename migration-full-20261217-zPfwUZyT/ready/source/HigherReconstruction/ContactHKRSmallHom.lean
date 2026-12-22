import HigherReconstruction.ContactHKRDiagonalHomSign
import HigherReconstruction.DiagonalNormalHom
import HigherReconstruction.DiagonalNormalFaithfulness

/-! The differential vanishes after graded bimodule Hom into E₀
on each honest small generator, with no vector-space dimension count. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open Finset HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem graded_test_zero (P : Palette k I) {n : ℕ} (d : ℤ)
    (F : ModuleAt k I n →ₗ[k] Exterior k I)
    (shifted : ∀ (m : Cell I n) {r : ℤ} {a : Exterior k I}, a ∈ (evenBar k I).G r →
      ∀ b : Exterior k I, F (single (k:=k) (A:=Exterior k I) m a b) =
        parity k (d*r) • (a * F (single (k:=k) (A:=Exterior k I) m 1 1) * b))
    (image : ∀ m : Cell I n, F (single (k:=k) (A:=Exterior k I) m 1 1) ∈
      (evenBar k I).G (d+(m.count none:ℤ))) (m : Cell I (n+1)) :
    F (derivative k I n (single m 1 1)) = 0 := by
  rw [derivative,D_apply,map_sum]
  apply sum_eq_zero
  intro c _
  by_cases h : 0 < m.count c
  · rw [lower_apply _ _ _ _ h]
    simp only [map_one,one_mul,mul_one]
    let x : ModuleAt k I n := single (m.prune c h) (axis k c) 1
    let y : ModuleAt k I n := single (m.prune c h) 1 (axis k c)
    change F (x - (τ (k:=k) m c) • y) = 0
    rw [F.map_sub x ((τ (k:=k) m c) • y), F.map_smul (τ (k:=k) m c) y]
    dsimp only [x,y]
    rw [shifted (m.prune c h) (axis_grade (k:=k) c) 1,
      shifted (m.prune c h) (evenBar k I).unit (axis k c),one_mul,mul_one,mul_zero]
    rw [show parity k 0 = 1 by simp [parity],one_smul,τ,← depth_prune m c h]
    rw [← axis_suspended,sub_add_cancel]
    exact lowered_face_zero P c d ((m.prune c h).count none : ℤ)
      (F (single (k:=k) (A:=Exterior k I) (m.prune c h) 1 1)) (image _) (by
        intro hc
        subst c
        rw [depth_prune m none h,if_pos rfl]
        have he := m.once
        omega)
  · rw [on_none _ _ m c h,map_zero]

theorem graded_hom_zero (P : Palette k I) {n : ℕ} (d : ℤ)
    (F : ModuleAt k I n →ₗ[k] Exterior k I)
    (shifted : ∀ {r : ℤ} {a : Exterior k I}, a ∈ (evenBar k I).G r →
      ∀ (b : Exterior k I) (z : ModuleAt k I n), F (actL n a (actR n b z)) =
        parity k (d*r) • (a * F z * b))
    (image : ∀ m : Cell I n, F (single (k:=k) (A:=Exterior k I) m 1 1) ∈
      (evenBar k I).G (d+(m.count none:ℤ))) {p : ℤ} {z : ModuleAt k I (n+1)}
    (hz : z ∈ grade (evenBar k I) (n+1) p) :
    F (derivative k I n z) = 0 := by
  have pure (m : Cell I (n+1)) :
      F (derivative k I n (single m 1 1)) = 0 := by
    apply graded_test_zero P d F _ image m
    intro m r a ha b
    simpa only [actR_single,actL_single,one_mul,mul_one] using shifted ha b (single m 1 1)
  have H : (F.comp (derivative k I n)) z ∈ (⊥ : Submodule k (Exterior k I)) := by
    refine bySingle (evenBar k I) _ _ hz ?_
    intro m a b r s ha hb hp
    have eq : single (k:=k) m a b = actL (n+1) a (actR (n+1) b (single m 1 1)) := by
      rw [actR_single,actL_single,one_mul,mul_one]
    rw [LinearMap.comp_apply,eq,signed_actions ha b, map_smul,shifted ha,pure m,
      mul_zero,zero_mul,smul_zero,smul_zero]
    exact Submodule.zero_mem _
  simpa using H

#print axioms graded_test_zero
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
#print axioms HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small.graded_hom_zero
