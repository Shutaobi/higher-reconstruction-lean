import HigherReconstruction.FormalJetPrincipalBaseChange

/-! Complete scalar extension of the principal hypersurface as the inverse
limit of its polynomial-jet base changes. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open scoped TensorProduct
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {J : Type w} [Fintype J] [DecidableEq J] (f : MvPowerSeries J k)
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
local notation "g" => MvPowerSeries.map (algebraMap k K) f

def stageChange (n : ℕ) :
    (K ⊗[k] stage f n) ≃ₐ[K] Quot (eqIdeal (k:=K) g) n :=
  (jetQuotIso (K:=K) f n).trans (stageIso g n).symm

def principalDrop {m n : ℕ} (h : m ≤ n) :
    (K ⊗[k] stage f n) →ₐ[K] K ⊗[k] stage f m :=
  (stageChange (K:=K) f m).symm.toAlgHom.comp
    ((drop (k:=K) (eqIdeal (k:=K) g) h).comp (stageChange (K:=K) f n).toAlgHom)

def EqCotower :=
  {a : ∀ n, K ⊗[k] stage f n //
    ∀ m n (h : m ≤ n), principalDrop (K:=K) f h (a n) = a m}

def principalJets (x : Hyp g) : EqCotower (K:=K) f := by
  let e := stageChange (K:=K) f
  refine ⟨fun n => (e n).symm (cut (k:=K) (eqIdeal (k:=K) g) n x), ?_⟩
  intro m n h
  change (e m).symm (drop (k:=K) (eqIdeal (k:=K) g) h
    (e n ((e n).symm (cut (k:=K) (eqIdeal (k:=K) g) n x)))) = _
  rw [(e n).apply_symm_apply,drop_cut]

theorem principalJets_bijective : Function.Bijective (principalJets (K:=K) f) := by
  let e := stageChange (K:=K) f
  letI := principal_complete g
  constructor
  · intro x y p
    apply cut_separates (k:=K) (eqIdeal (k:=K) g)
    intro n
    exact (e n).symm.injective (congrArg (fun a : EqCotower (K:=K) f => a.val n) p)
  · intro a
    let b := fun n => e n (a.val n)
    have hb : Coherent (k:=K) (eqIdeal (k:=K) g) b := by
      intro m n h
      have q := congrArg (e m) (a.property m n h)
      change e m ((e m).symm (drop (k:=K) (eqIdeal (k:=K) g) h (b n))) = b m at q
      rwa [(e m).apply_symm_apply] at q
    obtain ⟨x,hx⟩ := coherent_has_lift (eqIdeal (k:=K) g) b hb
    refine ⟨x,Subtype.ext (funext fun n => (e n).injective ?_)⟩
    change e n ((e n).symm _) = _
    rw [(e n).apply_symm_apply,hx n]

def hypMap : Hyp f →+* Hyp g :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {g})).comp
    (MvPowerSeries.map (algebraMap k K))) (by
      intro x hx
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul]
      change Ideal.Quotient.mk (Ideal.span {g}) g * _ = 0
      rw [show Ideal.Quotient.mk (Ideal.span {g}) g = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),zero_mul])

omit [Fintype J] [DecidableEq J] in
theorem quotient_rep (b : MvPowerSeries J K) (n : ℕ) :
    stageIso g n (cut (k:=K) (eqIdeal (k:=K) g) n (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk _ (cut (k:=K) (coordIdeal K J) n b) := by
  simp only [stageIso,AlgEquiv.trans_apply,cut]
  rfl

theorem principalJets_map (a : MvPowerSeries J k) (n : ℕ) :
    (principalJets (K:=K) f (hypMap (K:=K) f (Ideal.Quotient.mk _ a))).val n =
      (1 : K) ⊗ₜ[k] (Ideal.Quotient.mk _ (cut (k:=k) (coordIdeal k J) n a)) := by
  apply (stageChange (K:=K) f n).injective
  change (stageChange (K:=K) f n) ((stageChange (K:=K) f n).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  apply (stageIso g n).injective
  rw [show hypMap (K:=K) f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap k K) a) from rfl,
    quotient_rep (K:=K) f]
  change _ = stageIso g n ((stageIso g n).symm
    (jetQuotForward (K:=K) f n ((1 : K) ⊗ₜ[k] Ideal.Quotient.mk _ (cut (k:=k) (coordIdeal k J) n a))))
  rw [AlgEquiv.apply_symm_apply,jetQuotForward_tmul]
  exact congrArg (Ideal.Quotient.mk _) (jetIso_cut a n).symm

#print axioms principalJets_map
#print axioms principalJets_bijective
end HigherReconstruction.ContactDescent.Disk
