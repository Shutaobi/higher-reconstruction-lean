import HigherReconstruction.PeifferNodeOrder
import HigherReconstruction.PeifferNodePush
import HigherReconstruction.PeifferNodeLow

/-! # Exact comparison between powers on the polynomial cone and finite jets -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]

def incl (k : Type u) [Field k] : cone k →ₐ[k] Triple k :=
  (reflection k).base.val.comp (scalar k)

theorem incl_fixed (x : cone k) : negBoth k (incl k x) = incl k x := (scalar k x).property

theorem coeff_incl (x : cone k) (p : Poly) :
    coord p (incl k x) = forward k 0 x.val p := coord_ev (formalS k) rfl p _

theorem order_original {p : Weight} (hp : p ∈ left ∩ right 0) :
    level (original 0 p) = p.1+p.2.1 := by
  change 0 ≤ p.2.2 ∧ p.2.2 ≤ 2*(p.2.1:ℤ)+0 at hp
  simp only [level,original]
  omega

theorem read_back (x : cone k) (p : Weight) (hp : p ∈ left ∩ right 0) :
    coord (original 0 p) (incl k x) = x.val p := by
  have h := (cone_section k _).mp x.property
  rw [coeff_incl,forward_sum,Finsupp.finset_sum_apply,Finset.sum_eq_single p]
  · rw [Finsupp.single_eq_same]
  · intro q hq hne
    apply Finsupp.single_eq_of_ne
    intro e
    exact hne (congrArg Subtype.val ((identify 0).injective
      (a₁:=⟨p,hp⟩) (a₂:=⟨q,(Finsupp.mem_supported k _).mp h hq⟩)
      (Subtype.ext e))).symm
  · intro g
    rw [Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp g]

theorem incl_injective : Function.Injective (incl k) := by
  intro f g h
  apply Subtype.ext
  have e := ev_injective (formalS k) rfl (a₁:=forward k 0 f.val) (a₂:=forward k 0 g.val) h
  let a : Common k 0 := ⟨f.val,(cone_section k _).mp f.property⟩
  let b : Common k 0 := ⟨g.val,(cone_section k _).mp g.property⟩
  have z : convertBasis k 0 a = convertBasis k 0 b := by
    apply Subtype.ext
    rw [read,read];exact e
  have h' : a.val=b.val := congrArg Subtype.val ((convertBasis k 0).injective z)
  exact h'

theorem power_iff (n : ℕ) (x : cone k) :
    x ∈ origin k ^ n ↔ Below n (incl k x) 0 := by
  rw [power_eq]
  change (x.val : Weight →₀ k) ∈ Finsupp.supported k k (late n) ↔ _
  rw [Finsupp.mem_supported]
  have g := (cone_section k _).mp x.property
  constructor
  · intro h p hp
    rw [map_zero,coeff_incl,forward_sum,Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro q hq
    apply Finsupp.single_eq_of_ne
    intro e
    rw [e,order_original ((Finsupp.mem_supported k _).mp g hq)] at hp
    exact (not_le_of_gt hp) (h hq)
  · intro h p hp
    have g' := (Finsupp.mem_supported k _).mp g hp
    change n ≤ p.1+p.2.1
    by_contra! hn
    have e := h (original 0 p) ((order_original g').trans_lt hn)
    rw [read_back x p g',map_zero] at e
    exact (Finsupp.mem_support_iff.mp hp) e

theorem diff_iff (n : ℕ) (x y : cone k) :
    x-y ∈ origin k ^ n ↔ Below n (incl k x) (incl k y) := by
  rw [power_iff,map_sub]
  simp only [Below,map_sub,map_zero,sub_eq_zero]

#print axioms incl_injective
#print axioms diff_iff
end HigherReconstruction.ResidueDual.Node.Cech

