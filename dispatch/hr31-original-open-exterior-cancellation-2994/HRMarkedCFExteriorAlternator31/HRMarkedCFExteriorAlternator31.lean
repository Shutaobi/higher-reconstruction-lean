import HigherReconstruction.HHAngularCFAlternating

/-! The exact exterior-jet cancellation at a distinguished row:
transposing derivative slot 0 and that row's input leaves the
symmetric derivative and all other untouched inputs, reversing sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] [CharZero K] {r : ℕ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

def cfExteriorRowTerm31 (w : Fin r → Fin (r+1) → K) (D : Fin (r+1) → Fin (r+1) → K)
    (i : Fin r) (σ : Equiv.Perm (Fin (r+1))) : K :=
  ((Equiv.Perm.sign σ : ℤ) : K) * D (σ 0) (σ i.succ) *
    ∏ j ∈ Finset.univ.erase i, w j (σ j.succ)

omit [CharZero K] in
theorem cfExteriorRowTerm_swap31 (w : Fin r → Fin (r+1) → K)
    (D : Fin (r+1) → Fin (r+1) → K) (hs : ∀ j l, D j l = D l j)
    (i : Fin r) (σ : Equiv.Perm (Fin (r+1))) :
    cfExteriorRowTerm31 w D i (σ * Equiv.swap 0 i.succ) = -(cfExteriorRowTerm31 w D i σ) := by
  have ne : (0 : Fin (r+1)) ≠ i.succ := by
    intro h
    have e := congrArg Fin.val h
    change 0 = i.val+1 at e
    omega
  let τ := Equiv.swap (0 : Fin (r+1)) i.succ
  have h₀ : (σ * τ) 0 = σ i.succ := by simp [τ,Equiv.Perm.mul_apply]
  have hi : (σ * τ) i.succ = σ 0 := by simp [τ,Equiv.Perm.mul_apply]
  have signτ : ((Equiv.Perm.sign τ : ℤ) : K) = -1 := by
    dsimp only [τ]
    rw [Equiv.Perm.sign_swap ne]
    norm_num
  have hsgn : ((Equiv.Perm.sign (σ * τ) : ℤ) : K) = -((Equiv.Perm.sign σ : ℤ) : K) := by
    rw [map_mul,Units.val_mul,Int.cast_mul,signτ,mul_neg,mul_one]
  have hp : (∏ j ∈ Finset.univ.erase i, w j ((σ * τ) j.succ)) =
      ∏ j ∈ Finset.univ.erase i, w j (σ j.succ) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hj₀ : j.succ ≠ (0 : Fin (r+1)) := by simp
    have hji : j.succ ≠ i.succ := by
      intro e
      have q := congrArg Fin.val e
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa only [Fin.val_succ,Nat.succ.injEq] using q))
    rw [Equiv.Perm.mul_apply,show τ j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne hj₀ hji]
  change cfExteriorRowTerm31 w D i (σ * τ) = -(cfExteriorRowTerm31 w D i σ)
  rw [cfExteriorRowTerm31,cfExteriorRowTerm31,hsgn,h₀,hi,hs (σ i.succ) (σ 0),hp,neg_mul,neg_mul]

theorem cfExteriorRow_sumZero31 (w : Fin r → Fin (r+1) → K)
    (D : Fin (r+1) → Fin (r+1) → K) (hs : ∀ j l, D j l = D l j) (i : Fin r) :
    (∑ σ : Equiv.Perm (Fin (r+1)), cfExteriorRowTerm31 w D i σ) = 0 := by
  let τ := Equiv.swap (0 : Fin (r+1)) i.succ
  let f := cfExteriorRowTerm31 w D i
  have e : (∑ σ, f σ) = ∑ σ, -f σ := by
    apply Fintype.sum_equiv (Equiv.mulRight τ)
    intro σ
    change f σ = -f (σ * τ)
    rw [show f (σ * τ) = -f σ from cfExteriorRowTerm_swap31 w D hs i σ,neg_neg]
  have e' : (∑ σ, f σ) = -(∑ σ, f σ) := e.trans (Finset.sum_neg_distrib f)
  have zero : (2:K)*(∑ σ, f σ) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp e'
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

#print axioms cfExteriorRowTerm_swap31
#print axioms cfExteriorRow_sumZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
