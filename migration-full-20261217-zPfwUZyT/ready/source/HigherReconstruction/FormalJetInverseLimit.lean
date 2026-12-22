import HigherReconstruction.FormalJetBaseChange

/-! The completed scalar extension in the literal compatible finite jets.
No algebraic tensor product with the untruncated disk appears. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open scoped TensorProduct
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {J : Type w} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 2400000

def tensorDrop {m n : ℕ} (h : m ≤ n) :
    K ⊗[k] Layer k J n →ₐ[K] K ⊗[k] Layer k J m :=
  Algebra.TensorProduct.map (AlgHom.id K K) (drop (k:=k) (coordIdeal k J) h)

theorem extend_drop {m n : ℕ} (h : m ≤ n) (f : Layer k J n) :
    drop (k:=K) (coordIdeal K J) h (extend (algebraMap k K) J n f) =
      extend (algebraMap k K) J m (drop (k:=k) (coordIdeal k J) h f) := by
  obtain ⟨f,rfl⟩ := cut_surjective (k:=k) (coordIdeal k J) f
  rw [extend_cut,drop_cut,drop_cut,extend_cut]

theorem theta_drop {m n : ℕ} (h : m ≤ n) (f : K ⊗[k] Layer k J n) :
    drop (k:=K) (coordIdeal K J) h (theta (k:=k) (K:=K) (J:=J) n f) =
      theta (k:=k) (K:=K) (J:=J) m (tensorDrop (k:=k) (K:=K) (J:=J) h f) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [theta_tmul,map_smul,tensorDrop,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,theta_tmul,extend_drop]
  | add a b ea eb => simp only [map_add,ea,eb]

def Cotower :=
  {f : ∀ n, K ⊗[k] Layer k J n // ∀ m n (h : m ≤ n), tensorDrop (k:=k) (K:=K) (J:=J) h (f n) = f m}

def toCotower (f : MvPowerSeries J K) : Cotower (k:=k) (K:=K) (J:=J) := by
  let iso := fun n => jetIso (k:=k) (K:=K) (J:=J) n
  refine ⟨fun n => (iso n).symm (cut (k:=K) (coordIdeal K J) n f), ?_⟩
  intro m n h
  apply (iso m).injective
  change theta (k:=k) (K:=K) (J:=J) m
    (tensorDrop (k:=k) (K:=K) (J:=J) h ((iso n).symm (cut (k:=K) (coordIdeal K J) n f))) = _
  rw [← theta_drop]
  change drop (k:=K) (coordIdeal K J) h (iso n ((iso n).symm _)) = iso m ((iso m).symm _)
  rw [(iso m).apply_symm_apply, (iso n).apply_symm_apply, drop_cut]

theorem cotower_bijective :
    Function.Bijective (toCotower (k:=k) (K:=K) (J:=J)) := by
  let iso := fun n => jetIso (k:=k) (K:=K) (J:=J) n
  letI : IsAdicComplete (coordIdeal K J) (MvPowerSeries J K) := coordinate_adic_complete
  constructor
  · intro f g he
    apply cut_separates (k:=K) (coordIdeal K J)
    intro n
    exact (iso n).symm.injective (congrArg (fun x : Cotower (k:=k) (K:=K) (J:=J) => x.val n) he)
  · intro a
    let c := fun n => iso n (a.val n)
    have hc : Coherent (k:=K) (coordIdeal K J) c := by
      intro m n h
      change _ = iso m (a.val m)
      rw [show c n = theta (k:=k) (K:=K) (J:=J) n (a.val n) from rfl,theta_drop,a.property m n h]
      rfl
    obtain ⟨f,hf⟩ := coherent_has_lift (coordIdeal K J) c hc
    refine ⟨f, Subtype.ext (funext fun n => (iso n).injective ?_)⟩
    change iso n ((iso n).symm _) = _
    rw [(iso n).apply_symm_apply,hf n]

theorem toCotower_map (f : MvPowerSeries J k) (n : ℕ) :
    (toCotower (k:=k) (MvPowerSeries.map (algebraMap k K) f)).val n =
      (1 : K) ⊗ₜ[k] cut (k:=k) (coordIdeal k J) n f :=
  (jetIso (k:=k) (K:=K) (J:=J) n).symm_apply_eq.mpr (jetIso_cut f n).symm

#print axioms cotower_bijective
#print axioms toCotower_map
end HigherReconstruction.ContactDescent.Disk
