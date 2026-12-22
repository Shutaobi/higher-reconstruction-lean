import HigherReconstruction.AbsoluteOddHom

/-!
# Cohomology is the kernel modulo the image
The quotient below is formed on the actual map spaces, not the expected answer.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
universe u
variable {k : Type u} [Field k]

section Quotient
variable {U : Type u} [AddCommGroup U] [Module k U] {X Y Z : Submodule k U}
variable (δ : X →ₗ[k] Y) (dout : Y →ₗ[k] Z) (sq : ∀ x, dout (δ x) = 0)

def incoming : X →ₗ[k] LinearMap.ker dout :=
  LinearMap.codRestrict (LinearMap.ker dout) δ (fun x => LinearMap.mem_ker.mpr (sq x))

abbrev Cohomology := (LinearMap.ker dout) ⧸ (LinearMap.range (incoming δ dout sq))

def cycleQuotientEquiv (hin : δ = 0) (hout : dout = 0) :
    Cohomology δ dout sq ≃ₗ[k] Y := by
  let R := LinearMap.range (incoming δ dout sq)
  have hzero : incoming δ dout sq = 0 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change δ x = 0
    simp [hin]
  have hi : Function.Injective R.mkQ := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.ker_mkQ]
    change LinearMap.range (incoming δ dout sq) = ⊥; rw [hzero,LinearMap.range_zero]
  have hs : Function.Surjective (LinearMap.ker dout).subtype := by
    intro y
    exact ⟨⟨y,LinearMap.mem_ker.mpr (by simp [hout])⟩,rfl⟩
  exact (LinearEquiv.ofBijective R.mkQ ⟨hi,R.mkQ_surjective⟩).symm.trans
    (LinearEquiv.ofBijective (LinearMap.ker dout).subtype ⟨Submodule.subtype_injective _,hs⟩)
end Quotient

def δin : cochains k (-1) →ₗ[k] cochains k 0 := homD (-1)
def δout : cochains k 0 →ₗ[k] cochains k 1 := homD 0
theorem δin_zero : δin (k := k) = 0 := homD_zero (-1)
theorem δout_zero : δout (k := k) = 0 := homD_zero 0

theorem square_Hom (x : cochains k (-1)) : δout (δin x) = 0 :=
  by rw [δout_zero]; rfl

set_option maxHeartbeats 500000

abbrev AbsoluteH0 (k : Type u) [Field k] :=
  Cohomology (k := k) (X := (cochains k (-1))) (Y := (cochains k 0)) (Z := (cochains k 1))
    (δin (k := k)) (δout (k := k)) (square_Hom (k := k))

def absRepresentatives (k : Type u) [Field k] :=
  cycleQuotientEquiv (k := k) (X := (cochains k (-1))) (Y := (cochains k 0)) (Z := (cochains k 1))
    (δin (k := k)) (δout (k := k)) (square_Hom (k := k))
    (δin_zero (k := k)) (δout_zero (k := k))

/-- Additive result only: product is computed separately via chain lifts. -/
def absoluteH0Equiv (k : Type u) [Field k] :
    AbsoluteH0 k ≃ₗ[k] (PowerSeries k × PowerSeries k) :=
  (absRepresentatives k).trans (absoluteCochainsEquiv k)

/-- A degree-zero class whose η-coordinates have infinite support. -/
theorem eta_infinite (k : Type u) [Field k] :
    ∃ c : AbsoluteH0 k, ∀ n : ℕ,
      (absRepresentatives k c).val 1 (genH n) = 1 := by
  refine ⟨(absRepresentatives k).symm (writePS 0 (PowerSeries.mk fun _ => 1)), ?_⟩
  intro n
  simp [writePS_apply,genH]

theorem not_direct_sum (k : Type u) [Field k] :
    ∃ c : AbsoluteH0 k, ¬ ∃ v : Jets k, ∀ n : ℕ,
      (absRepresentatives k c).val 1 (genH n) = v n := by
  obtain ⟨c,hc⟩ := eta_infinite k
  refine ⟨c,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨n,hn⟩ := v.support.exists_notMem
  exact one_ne_zero ((hc n).symm.trans ((hv n).trans (Finsupp.notMem_support_iff.mp hn)))

#print axioms absoluteH0Equiv
#print axioms not_direct_sum
end HigherReconstruction.AbsoluteFixture
