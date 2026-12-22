import HigherReconstruction.HHBarElevQuasi
import HigherReconstruction.HHBarSmithProject
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Smith's Eq. (3) changes the sign of the unary differential on
one parity. Its kernel and image on the *total* graded vector space
are unchanged, with no use of a bounded homogeneous basis. -/

namespace Smith
variable {r : List B → Letters k B} {f : List A → Letters k B}

theorem psi_single (h : B → ℤ) (b : B) :
    parityLetter h (Finsupp.single b (1:k)) = koszulSign k (h b) • Finsupp.single b 1 :=
  parityLetter_grade h _ _ fun a ha => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single a b (1:k)).mp ha
    rfl

theorem psi_component {x : Letters k B} (hx : ∀ b ∈ x.support, h b ≡ n [ZMOD 2]) :
    parityLetter h x = koszulSign k n • x := by
  conv_lhs => rw [← Finsupp.sum_single x,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single x,Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro b hb
  rw [show Finsupp.single b (x b) = x b • Finsupp.single b (1:k) by simp,
    map_smul,psi_single,sign_congr (hx b hb),smul_comm]

theorem unary_psi (h : B → ℤ) (r : List B → Letters k B) (x : Letters k B) :
    unary (adjust h r) x = unary r (-parityLetter h x) := by
  have eq : unary (adjust h r) = (unary r).comp (-parityLetter h) := by
    apply Finsupp.lhom_ext
    intro a t
    rw [show Finsupp.single a t = t • Finsupp.single a (1:k) by simp,map_smul,map_smul]
    congr 1
    rw [unary_single, LinearMap.comp_apply, LinearMap.neg_apply,psi_single,
      map_neg,map_smul,unary_single,adjust,← neg_smul,neg_sign]
    simp [degree,add_comm]
  exact LinearMap.congr_fun eq x

theorem psi_unary (hr : Parity h h 1 r) (x : Letters k B) :
    unary (adjust h r) x = parityLetter h (unary r x) := by
  have eq : unary (adjust h r) = (parityLetter h).comp (unary r) := by
    apply Finsupp.lhom_ext
    intro a t
    rw [show Finsupp.single a t = t • Finsupp.single a (1:k) by simp,map_smul,map_smul]
    congr 1
    rw [unary_single,LinearMap.comp_apply,unary_single,adjust,psi_component (hr [a]),
      add_comm 1]
  exact LinearMap.congr_fun eq x

theorem change_qi (hr : Parity h h 1 r) (e : LeftQuasi f r) :
    LeftQuasi f (adjust h r) := by
  constructor
  · intro x
    rw [psi_unary hr,e.closed,map_zero]
  · intro x y eq
    rw [unary_psi] at eq
    exact e.reflect _ _ eq
  · intro y hy
    have h₀ : unary r y = 0 := by
      have u := psi_unary (adjusted hr) y
      rw [invol,hy,map_zero] at u
      exact u
    obtain ⟨x,z,hz⟩ := e.onto y h₀
    refine ⟨x,-parityLetter h z,?_⟩
    have u := unary_psi h (adjust h r) z
    rw [invol] at u
    rw [hz,u]

end Smith
#print axioms Smith.psi_unary
#print axioms Smith.change_qi
end HigherReconstruction.Characteristic.Unfold
