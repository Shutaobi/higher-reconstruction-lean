import HigherReconstruction.FormalJetPrincipalTower
import HigherReconstruction.FormalJetInverseLimit

/-! Base change of an actual principal relation at a finite jet. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open scoped TensorProduct
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {J : Type w} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6000

variable (f : MvPowerSeries J k) (n : ℕ)
local notation "g" => MvPowerSeries.map (algebraMap k K) f
local notation "L" => Layer k J n
local notation "B" => Layer K J n
local notation "q" => cut (k:=k) (coordIdeal k J) n
local notation "p" => cut (k:=K) (coordIdeal K J) n
local notation "I₀" => Ideal.span {q f}
local notation "I₁" => Ideal.span {p g}
local notation "Θ" => jetIso (k:=k) (K:=K) (J:=J) n

def jetQuotThru : K ⊗[k] L →ₐ[K] K ⊗[k] stage f n :=
  Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k I₀)

private theorem kills_one : (jetQuotThru (K:=K) f n) ((Θ).symm (p g)) = 0 := by
  rw [show (Θ).symm (p g) = (1 : K) ⊗ₜ[k] q f from
      (Θ).symm_apply_eq.mpr (jetIso_cut f n).symm,
    jetQuotThru,Algebra.TensorProduct.map_tmul]
  rw [show (Ideal.Quotient.mkₐ k I₀) (q f) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),TensorProduct.tmul_zero]

def jetQuotBack : stage g n →ₐ[K] K ⊗[k] stage f n :=
  Ideal.Quotient.liftₐ I₁ ((jetQuotThru (K:=K) f n).comp (Θ).symm.toAlgHom) (by
    intro y hy
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [map_mul]
    change jetQuotThru (K:=K) f n ((Θ).symm (p g)) * _ = 0
    rw [kills_one,zero_mul])

def jetQuotForward : K ⊗[k] stage f n →ₐ[K] stage g n :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (Ideal.Quotient.liftₐ I₀
    (((Ideal.Quotient.mkₐ K I₁).restrictScalars k).comp (extendAlg (J:=J) n)) (by
      intro y hy
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [map_mul]
      change (Ideal.Quotient.mk I₁) (extend (algebraMap k K) J n (q f)) * _ = 0
      rw [extend_cut,show (Ideal.Quotient.mk I₁) (p g) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),zero_mul]))
    fun _ _ => Commute.all _ _

theorem jetQuotForward_tmul (a : K) (b : L) :
    jetQuotForward (K:=K) f n (a ⊗ₜ[k] Ideal.Quotient.mk I₀ b) =
      Ideal.Quotient.mk I₁ (theta (k:=k) (K:=K) (J:=J) n (a ⊗ₜ[k] b)) := by
  rw [theta_tmul,Algebra.smul_def,map_mul]
  rfl

theorem jetQuotBack_forward (z : K ⊗[k] stage f n) :
    jetQuotBack (K:=K) f n (jetQuotForward (K:=K) f n z) = z := by
  have H : (jetQuotBack (K:=K) f n).comp (jetQuotForward (K:=K) f n) = AlgHom.id _ _ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [AlgHom.comp_apply,AlgHom.id_apply]
    rw [jetQuotForward_tmul]
    change jetQuotThru (K:=K) f n ((Θ).symm (Θ (a ⊗ₜ[k] b))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun H z

theorem jetQuotForward_back (z : stage g n) :
    jetQuotForward (K:=K) f n (jetQuotBack (K:=K) f n z) = z := by
  have H : (jetQuotForward (K:=K) f n).comp (jetQuotThru (K:=K) f n) =
      (Ideal.Quotient.mkₐ K I₁).comp (Θ).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply,jetQuotThru,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    exact jetQuotForward_tmul f n a b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  have h := DFunLike.congr_fun H ((Θ).symm b)
  change jetQuotForward (K:=K) f n (jetQuotThru (K:=K) f n ((Θ).symm b)) =
    (Ideal.Quotient.mk I₁) (Θ ((Θ).symm b)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

def jetQuotIso : (K ⊗[k] stage f n) ≃ₐ[K] stage g n :=
  AlgEquiv.ofAlgHom (jetQuotForward (K:=K) f n) (jetQuotBack (K:=K) f n)
    (AlgHom.ext (jetQuotForward_back f n)) (AlgHom.ext (jetQuotBack_forward f n))

#print axioms jetQuotIso
end HigherReconstruction.ContactDescent.Disk
