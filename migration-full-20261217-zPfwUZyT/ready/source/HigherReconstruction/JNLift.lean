import HigherReconstruction.FJLift

/-!
# A relation in m² cannot cut out a regular quotient

Lift a weak parameter sequence to the ambient ring.  Multiplication by
the defining equation is still injective modulo all its chosen lifts,
not merely modulo an initial segment. No dimension theorem is needed.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Hyp
open IsLocalRing Depth
universe u
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (h : Hyp S R)
local notation "π" => algebraMap S R
set_option maxHeartbeats 900000
set_option maxRecDepth 4500

/-- The ideal of lifts, excluding the equation. -/
theorem lifted (l : List R) (r : Weak R l) :
    ∃ s : List S, (∀ x : S, π x ∈ part l R ↔ ∃ y : S, x - h.w*y ∈ part s S) ∧
      ∀ x : S, h.w*x ∈ part s S → x ∈ part s S := by
  induction l with
  | nil =>
    refine ⟨[],fun x => ?_,fun x hx => ?_⟩
    · simp only [Depth.nil,h.zero,sub_eq_zero,eq_comm]
    · rw [Depth.nil] at hx ⊢
      exact h.reg (hx.trans (mul_zero _).symm)
  | cons a l ih =>
    rw [Weak] at r
    obtain ⟨s,e,cancel⟩ := ih r.1
    obtain ⟨b,rfl⟩ := h.onto a
    refine ⟨b::s,fun x => ?_,fun x hx => ?_⟩
    · constructor
      · rw [Depth.cons]
        rintro ⟨z,hz,v,hv⟩
        obtain ⟨u,rfl⟩ := h.onto v
        have hm : π (x-b*u) ∈ part l R := by
          rw [map_sub,map_mul,←hv,smul_eq_mul,add_sub_cancel_right]
          exact hz
        obtain ⟨t,ht⟩ := (e _).mp hm
        exact ⟨t,(Depth.cons _ _ _).mpr ⟨_,ht,u,by
          rw [smul_eq_mul,sub_right_comm,sub_add_cancel]⟩⟩
      · rintro ⟨t,ht⟩
        obtain ⟨z,hz,u,hu⟩ := (Depth.cons _ _ _).mp ht
        refine (Depth.cons _ _ _).mpr ⟨π z,(e _).mpr ⟨0,by rw [mul_zero,sub_zero];exact hz⟩,π u,?_⟩
        rw [smul_eq_mul] at hu
        rw [smul_eq_mul,←map_mul,←map_add,hu,map_sub,map_mul,h.kill,zero_mul,sub_zero]
    · obtain ⟨z,hz,u,hu⟩ := (Depth.cons _ _ _).mp hx
      rw [smul_eq_mul] at hu
      have hv : π z ∈ part l R := (e _).mpr ⟨0,by rw [mul_zero,sub_zero];exact hz⟩
      have hzero := congrArg π hu
      rw [map_add,map_mul,map_mul,h.kill,zero_mul] at hzero
      have hum : π u ∈ part l R := r.2 _ (by
        rw [smul_eq_mul,show π b * π u = -π z from eq_neg_of_add_eq_zero_right hzero]
        exact (part l R).neg_mem hv)
      obtain ⟨t,ht⟩ := (e _).mp hum
      refine (Depth.cons _ _ _).mpr ⟨x-b*t,cancel _ ?_,t,by rw [smul_eq_mul,sub_add_cancel]⟩
      rw [mul_sub,←hu,mul_left_comm h.w b,add_sub_assoc,←mul_sub]
      exact (part s S).add_mem hz ((part s S).smul_mem b ht)

variable [IsLocalRing S] [IsLocalRing R]
local notation "𝔪" => maximalIdeal S

theorem tangent (l : List R) (gen : ideal l = maximalIdeal R) (r : Weak R l) :
    h.w ∉ 𝔪^2 := by
  obtain ⟨s,e,cancel⟩ := h.lifted l r
  have eq (x : S) : x ∈ 𝔪 ↔ ∃ y : S, x - h.w*y ∈ part s S := by
    rw [←e,Depth.scalar,gen,h.preimage_max]
  intro hw
  rw [pow_two] at hw
  obtain ⟨y,hy,he⟩ : ∃ y ∈ 𝔪, h.w - h.w*y ∈ part s S := by
    refine Submodule.smul_induction_on (p:=fun x : S => ∃ y ∈ 𝔪, x - h.w*y ∈ part s S) hw ?_ ?_
    · intro a ha x hx
      obtain ⟨t,ht⟩ := (eq _).mp hx
      refine ⟨a*t,(maximalIdeal S).mul_mem_right _ ha,?_⟩
      rw [smul_eq_mul,mul_left_comm h.w a,←mul_sub]
      exact (part s S).smul_mem a ht
    · rintro x z ⟨a,ha,u⟩ ⟨b,hb,v⟩
      refine ⟨a+b,(maximalIdeal S).add_mem ha hb,?_⟩
      rw [mul_add,add_sub_add_comm]
      exact (part s S).add_mem u v
  have hz : 1-y ∈ part s S := cancel _ (by rw [mul_sub,mul_one];exact he)
  have hm := (eq (1-y)).mpr ⟨0,by rw [mul_zero,sub_zero];exact hz⟩
  have ho := (maximalIdeal S).add_mem hm hy
  rw [sub_add_cancel] at ho
  exact ho isUnit_one

#print axioms lifted
#print axioms tangent
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Hyp

