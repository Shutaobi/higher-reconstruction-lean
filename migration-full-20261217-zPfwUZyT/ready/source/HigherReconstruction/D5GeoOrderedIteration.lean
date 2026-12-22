import HigherReconstruction.D5GeoOrderedBounds

/-!
# Ordered evaluation of an arbitrary formal path series

The time parameter in raw paths is central, whereas its replacement is
only central modulo the destination relations. Hence the substitution is
initially additive, not a homomorphism on raw paths. Rightmost arrows and
then leading t's specify a unique normal order.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered


structure Change (K : Type*) [Field K] where
  T : P K
  U : Edge → P K
  delta : T - τ K ∈ L K 2
  tangent : ∀ j, U j - arrow j ∈ L K 2
  left : ∀ j, e (src j) * U j = U j
  right : ∀ j, U j * e (src (rev j)) = U j

namespace Change
variable (C : Change K)

theorem T_small : C.T ∈ L K 1 := by
  simpa using (L K 1).add_mem (anti (by decide : 1≤2) C.delta) τ_small

theorem U_small (j : Edge) : C.U j ∈ L K 1 := by
  simpa using (L K 1).add_mem (anti (by decide : 1≤2) (C.tangent j)) (arrows_high j)

def update (g : P K →+ P K) : P K →+ P K where
  toFun p := head p + C.T * g (smaller p) + ∑ j, g (rstrip j p) * C.U j
  map_zero' := by
    have z : smaller (0 : P K) = 0 := by
      have h := smaller_add (0:P K) 0
      rw [add_zero] at h
      exact (add_eq_left.mp h.symm)
    have t (j : Edge) : rstrip j (0 : P K) = 0 := by
      apply ext;intros; simp [read_suffix]
    simp [z,t,head_zero (Ideal.zero_mem _)]
  map_add' p q := by
    simp only [head_add,smaller_add,rstrip_add,map_add,mul_add,add_mul,Finset.sum_add_distrib]
    abel

theorem update_apply (g : P K →+ P K) (p : P K) :
    C.update g p = head p + C.T * g (smaller p) + ∑ j, g (rstrip j p) * C.U j := rfl

theorem contract {n : ℕ} {g h : P K →+ P K}
    (close : ∀ x, g x - h x ∈ L K n) (p : P K) :
    C.update g p - C.update h p ∈ L K (n+1) := by
  rw [update_apply,update_apply,add_sub_add_comm,add_sub_add_left_eq_sub,
    ← mul_sub,← Finset.sum_sub_distrib]
  refine (L K _).add_mem ?_ (Submodule.sum_mem _ ?_)
  · simpa only [Nat.add_comm 1 n] using product C.T_small (close (smaller p))
  intro j _
  rw [← sub_mul]
  exact product (close _) (C.U_small j)

def iterate : ℕ → P K →+ P K
  | 0 => 0
  | n+1 => C.update (iterate n)

theorem successive (n : ℕ) (p : P K) : C.iterate (n+1) p - C.iterate n p ∈ L K n := by
  induction n generalizing p with
  | zero => exact anywhere _
  | succ n ih => exact C.contract ih p

theorem has_limit (p : P K) :
    ∃ y, ∀ n, y - C.iterate n p ∈ L K n :=
  complete_paths (fun n => C.iterate n p) (fun n => C.successive n p)

def apply (p : P K) := (C.has_limit p).choose

theorem close (p : P K) (n : ℕ) : C.apply p - C.iterate n p ∈ L K n :=
  (C.has_limit p).choose_spec n

def action : P K →+ P K where
  toFun := C.apply
  map_zero' := by
    apply separated
    intro n
    simpa using C.close 0 n
  map_add' p q := by
    apply eq_of_jets
    intro n
    have h := (L K n).sub_mem (C.close (p+q) n) ((L K n).add_mem (C.close p n) (C.close q n))
    rw [map_add,← add_sub_add_comm,sub_sub_sub_cancel_right] at h
    exact h

theorem fixed : C.action = C.update C.action := by
  apply AddMonoidHom.ext
  intro p
  apply eq_of_jets
  intro n
  have d : C.update C.action p - C.iterate (n+1) p ∈ L K (n+1) :=
    C.contract (g:=C.action) (h:=C.iterate n) (fun x => C.close x n) p
  have e := (L K (n+1)).sub_mem (C.close p (n+1)) d
  rw [sub_sub_sub_cancel_right] at e
  exact anti (Nat.le_succ n) e

theorem unfold_action (p : P K) :
    C.action p = head p + C.T * C.action (smaller p) + ∑ j, C.action (rstrip j p) * C.U j :=
  DFunLike.congr_fun C.fixed p

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
