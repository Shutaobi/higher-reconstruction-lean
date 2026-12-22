import HigherReconstruction.OddRoofDRSourceInsertion
/-! Fixed tensors on the actual positive shifted source. The arity
normalization uses the INPUT factorial, not the OUTPUT factorial. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction
open DiscChart Grid.Sym
open Grid.Sym.Power.Slice (Cuts)
open scoped TensorProduct Classical
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W : ℕ}
set_option maxHeartbeats 1200000

abbrev SourceFixed (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (n : ℕ) :=
    Action.stable (TargetAction.signed (k:=k) (Mixed.Grade k I W 1) n)

def sourceOrbit (n : ℕ) : S k I W 1 n →ₗ[k] SourceFixed k I W n :=
  (Action.orbit (TargetAction.signed (k:=k) (Mixed.Grade k I W 1) n)).codRestrict _
    (Action.orbit_fixed _)

def Q₁fixed (n : ℕ) : SourceFixed k I W n →ₗ[k] SourceFixed k I W n := 0

def Q₂fixed (o : Weight.Labels I) (n : ℕ) :
    SourceFixed k I W (2+n) →ₗ[k] SourceFixed k I W (1+n) :=
  ((Nat.factorial (2+n) : k)⁻¹ •
    ((sourceOrbit (k:=k) (I:=I) (W:=W) (1+n)).comp (Q₂ o n))).comp
      (SourceFixed k I W (2+n)).subtype

omit [CharZero k] in
theorem head_on_fixed (o : Weight.Labels I) (n : ℕ)
    (z : SourceFixed k I W (2+n)) :
    Q₂ o n z.val = (Fintype.card (Cuts 2 n) : k) • contracted o n z.val := by
  have e (τ : Cuts 2 n) : TargetAction.act (Mixed.Grade k I W 1) τ.val z.val = z.val :=
    (Action.stable_iff _ _).mp z.property τ.val
  simp only [Q₂,LinearMap.sum_apply,choosePair,LinearMap.comp_apply,e,
    Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

omit [CharZero k] in
theorem fixed_apply (o : Weight.Labels I) (n : ℕ) (z : SourceFixed k I W (2+n)) :
    Q₂fixed o n z = ((Nat.factorial (2+n):k)⁻¹ * (Fintype.card (Cuts 2 n):k)) •
      sourceOrbit (k:=k) (I:=I) (W:=W) (1+n) (contracted o n z.val) := by
  simp only [Q₂fixed,LinearMap.comp_apply,LinearMap.smul_apply,Submodule.subtype_apply]
  rw [head_on_fixed,map_smul,smul_smul]

theorem pair_card (n : ℕ) : Fintype.card (Cuts 2 n) = Nat.choose (2+n) 2 := by
  rw [Fintype.card_congr (pairIndex n)]
  classical
  let s := (Finset.univ : Finset (Fin (2+n))).powersetCard 2
  have e : {t : Finset (Fin (2+n)) // t.card = 2} ≃ ↥s :=
    Equiv.subtypeEquivProp (by funext t; apply propext; simp [s,Finset.mem_powersetCard])
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem fixed_normalized (o : Weight.Labels I) (n : ℕ) (z : SourceFixed k I W (2+n)) :
    Q₂fixed o n z = (2 * (Nat.factorial n:k))⁻¹ •
      sourceOrbit (k:=k) (I:=I) (W:=W) (1+n) (contracted o n z.val) := by
  rw [fixed_apply,pair_card]
  congr 1
  have e : (Nat.choose (2+n) 2:k) * (2 * (Nat.factorial n:k)) = (Nat.factorial (2+n):k) := by
    exact_mod_cast (show Nat.choose (2+n) 2 * (2 * Nat.factorial n) = Nat.factorial (2+n) by
      have h := Nat.choose_mul_factorial_mul_factorial (n:=2+n) (k:=2) (by omega)
      simpa [Nat.mul_assoc] using h)
  have a : (Nat.factorial (2+n):k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2+n)
  have b : (2 * (Nat.factorial n:k)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Nat.factorial_ne_zero n)
  field_simp
  exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)).mpr (by simpa [mul_assoc] using e)

#print axioms head_on_fixed
#print axioms fixed_apply
#print axioms fixed_normalized
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
