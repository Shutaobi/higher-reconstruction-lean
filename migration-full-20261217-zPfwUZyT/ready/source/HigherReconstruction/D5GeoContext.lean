import HigherReconstruction.D5GeoOrderedBounds

/-!
# Two-sided context depth of a relation inside a fixed path jet

At depth zero take the actual relation ideal modulo Lᴺ. Every increase
adds one letter on either side. We work in raw paths retaining Lᴺ
throughout, so no completeness assertion about products of closed ideals
is needed.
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

variable {b : Weyl.Vec (Base K)} {N n : ℕ}

def context (b : Weyl.Vec (Base K)) (N : ℕ) : ℕ → Ideal (P K)
  | 0 => jet (ideal K) b N
  | n+1 => (L K 1 * context b N n ⊔ context b N n * L K 1) ⊔ L K N

theorem sup_two (I J : Ideal (P K)) [I.IsTwoSided] [J.IsTwoSided] :
    (I⊔J).IsTwoSided := by
  constructor
  intro x y hx
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp hx
  rw [← e,add_mul]
  exact Submodule.mem_sup.mpr ⟨_,I.mul_mem_right _ hu,_,J.mul_mem_right _ hw,rfl⟩

instance context_two : (context b N n).IsTwoSided := by
  induction n with
  | zero => rw [context];infer_instance
  | succ n ih =>
    letI : (context b N n).IsTwoSided := ih
    rw [context]
    letI := sup_two (L K 1 * context b N n) (context b N n * L K 1)
    exact sup_two _ _

theorem contained : L K N ≤ context b N n := by
  cases n <;> rw [context] <;> exact le_sup_right

theorem original : closed (ideal K) b ≤ context b N 0 := by
  rw [context,closed]
  exact iInf_le _ _

theorem next_le : context b N (n+1) ≤ context b N n := by
  rw [context]
  exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right) contained

theorem attach_left {p q : P K} (h : p ∈ L K 1) (g : q ∈ context b N n) :
    p*q ∈ context b N (n+1) := by
  rw [context]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Ideal.mul_mem_mul h g))

theorem attach_right {p q : P K} (h : p ∈ context b N n) (g : q ∈ L K 1) :
    p*q ∈ context b N (n+1) := by
  rw [context]
  exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.mul_mem_mul h g))

theorem attach_many_left {p q : P K} {m : ℕ} (h : p ∈ L K m)
    (g : q ∈ context b N n) : p*q ∈ context b N (n+m) := by
  induction m generalizing p with
  | zero => exact (context b N n).mul_mem_left _ g
  | succ m ih =>
    obtain ⟨r,u,hr,hu,e⟩ := left_split h
    rw [e,add_mul,Finset.sum_mul,mul_assoc]
    refine Submodule.add_mem _ (attach_left τ_small (ih hr)) (Submodule.sum_mem _ ?_)
    intro j _
    rw [mul_assoc]
    exact attach_left (arrows_high j) (ih (hu j))

theorem attach_many_right {p q : P K} {m : ℕ} (h : p ∈ context b N n)
    (g : q ∈ L K m) : p*q ∈ context b N (n+m) := by
  induction m generalizing q with
  | zero => exact (context b N n).mul_mem_right _ h
  | succ m ih =>
    obtain ⟨r,u,hr,hu,e⟩ := right_split g
    have er : τ K*r=r*τ K := by rw [left_τ,right_τ]
    rw [e,er,mul_add,Finset.mul_sum,← mul_assoc]
    refine Submodule.add_mem _ (attach_right (ih hr) τ_small) (Submodule.sum_mem _ ?_)
    intro j _
    rw [← mul_assoc]
    exact attach_right (ih (hu j)) (arrows_high j)

theorem context_high (low : ∀ i, b i ∈ ideal K ^ 2) (h : n+2 ≤ N) :
    context b N n ≤ L K (n+2) := by
  induction n with
  | zero =>
    rw [context,jet]
    refine sup_le ?_ (anti h)
    intro p hp
    change p ∈ TwoSidedIdeal.span ({defect b} : Set (P K)) at hp
    induction hp using TwoSidedIdeal.span_induction with
    | mem x hx => obtain rfl : x = defect b := hx;exact defect_high b low
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | neg _ _ hx => exact Submodule.neg_mem _ hx
    | left_absorb _ _ _ hx => exact Ideal.mul_mem_left _ _ hx
    | right_absorb _ _ _ hx => exact Ideal.mul_mem_right _ _ hx
  | succ m ih =>
    have t := ih (by omega)
    rw [context]
    refine sup_le (sup_le (Ideal.mul_le.mpr ?_) (Ideal.mul_le.mpr ?_)) (anti h)
    · intro p hp q hq
      simpa only [Nat.add_comm 1 (m+2)] using product hp (t hq)
    · intro p hp q hq;exact product (m:=m+2) (n:=1) (t hp) hq


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
