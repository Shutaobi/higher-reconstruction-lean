import HigherReconstruction.FormalJetPrincipalLimit
import HigherReconstruction.PeifferJetAscent
import HigherReconstruction.PeifferJetLabels

/-! Native quotient map of the same chosen substitution, before any
residual comparison or contact-orbit descent. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open MvPowerSeries
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} {J : Type z} [Fintype I] [Fintype J]
variable {f : MvPowerSeries I k} {g : MvPowerSeries J k}
variable (σ : MvPowerSeries I k ≃ₐ[k] MvPowerSeries J k) (a : (MvPowerSeries J k)ˣ)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5800

omit [Fintype I] [Fintype J] in
def contactNative (h : σ f = a*g) : Hyp f ≃ₐ[k] Hyp g :=
  Ideal.quotientEquivAlg _ _ σ (by
    rw [Ideal.map_span,Set.image_singleton]
    change Ideal.span {g} = Ideal.span {σ f}
    rw [h,le_antisymm_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    refine ⟨⟨↑a⁻¹,?_⟩,⟨↑a,mul_comm _ _⟩⟩
    rw [mul_comm _ (↑a⁻¹ : MvPowerSeries J k),←mul_assoc,Units.inv_mul,one_mul])

theorem contactNative_change {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    (h : σ f = a*g) (x : Hyp f) :
    hypMap (K:=K) g (contactNative σ a h x) =
      contactNative (extendEquiv σ K) (Units.map (MvPowerSeries.map (σ:=J) (algebraMap k K)).toMonoidHom a)
        (extend_equation σ K h) (hypMap (K:=K) f x) := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k K) (σ b)) =
    Ideal.Quotient.mk _ (extendEquiv σ K (MvPowerSeries.map (algebraMap k K) b))
  rw [natural]

theorem contactJet_change {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    [DecidableEq J] (h : σ f = a*g) (x : Hyp f) (n : ℕ) :
    (principalJets (K:=K) g
      (hypMap (K:=K) g (contactNative σ a h x))).val n =
    (principalJets (K:=K) g
      (contactNative (extendEquiv σ K) (Units.map (MvPowerSeries.map (σ:=J) (algebraMap k K)).toMonoidHom a)
        (extend_equation σ K h) (hypMap (K:=K) f x))).val n := by
  rw [contactNative_change]

theorem rename_extend_eq (ρ : I ≃ J) :
    extendEquiv (rename k ρ) K = rename K ρ := by
  apply AlgEquiv.ext
  intro x
  change substAlgHom (scaled_subst (rename k ρ) K) x = rename K ρ x
  rw [coe_substAlgHom,rename_apply]
  have e : scaled (rename k ρ) K = fun i => X (ρ i) := by
    funext i
    rw [scaled,rename_apply,subst_X (vars k ρ),MvPowerSeries.map_X]
  rw [e]

#print axioms contactNative_change
#print axioms contactJet_change
#print axioms rename_extend_eq
end HigherReconstruction.ContactDescent.Disk
