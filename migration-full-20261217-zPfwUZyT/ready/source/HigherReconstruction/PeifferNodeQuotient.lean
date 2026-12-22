import HigherReconstruction.PeifferNodeSkew

/-! # The actual degree-zero derived quotient of the averaging idempotent -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]

theorem cancel_two (k : Type u) [Field k] [NeZero (2:k)]
    {M : Type u} [AddCommGroup M] [Module k M] (x : M)
    (h : x+x=0) : x=0 := by
  have g : (2:k) • x = 0 := (two_smul k x).trans h
  have f := congrArg (fun y : M => (2:k)⁻¹ • y) g
  simpa only [inv_smul_smul₀ (NeZero.ne (2:k)),smul_zero] using f

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)

theorem kill_e : W.fragment.q W.e = 0 := (W.fragment.q_zero _).mpr ⟨W.h,W.dh⟩

theorem sign_j (x : S) : Y.sign (Y.j x) = r.eval x := Y.χ_j x
theorem sign_z : Y.sign Y.z = -1 := Y.χ_z

theorem quotient_z : W.fragment.q Y.z = -1 := by
  have h := congrArg W.fragment.q Y.average
  rw [map_add,map_one,map_add,kill_e,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable [NeZero (2:k)]
theorem sign_e : Y.sign W.e = 0 := by
  have h := congrArg Y.sign Y.average
  rw [map_add,map_one,map_add,Y.sign_z,neg_add_cancel] at h
  exact cancel_two k _ h.symm

theorem sign_boundary (u : W.U) : Y.sign (W.d₁ u) = 0 := by
  apply W.span1 (fun x => Y.sign (W.d₁ x) = 0) _ _ _ u
  · simp
  · intro x y hx hy
    rw [W.d₁_word x y hx hy,map_mul,← hx,map_mul,Y.sign_e,mul_zero,zero_mul]
  · intro x y h g
    rw [map_add,map_add,h,g,add_zero]

def onH : W.fragment.H0 →ₐ[k] O k :=
  Ideal.Quotient.liftₐ W.fragment.boundaries Y.sign (by
    rintro _ ⟨u,rfl⟩
    exact Y.sign_boundary u)

theorem onH_q (x : Λ) : Y.onH (W.fragment.q x) = Y.sign x := rfl

def lift : O k →ₐ[k] W.fragment.H0 := (W.fragment.q.comp Y.j).comp r.embed

theorem onH_lift (x : O k) : Y.onH (Y.lift x) = x := by
  change Y.onH (W.fragment.q (Y.j (r.embed x))) = _
  rw [onH_q,Y.sign_j,r.cancel]

theorem kill_neg (x : S) (h : r.σ x = -x) : W.fragment.q (Y.j x) = 0 := by
  have g := congrArg W.fragment.q (Y.twist x)
  rw [map_mul,map_mul,h,map_neg,map_neg,Y.quotient_z,neg_one_mul,mul_neg_one,neg_neg] at g
  apply cancel_two k
  exact (congrArg (· + W.fragment.q (Y.j x)) g.symm).trans (neg_add_cancel _)

theorem along_fixed (x : S) : W.fragment.q (Y.j x) = Y.lift (r.eval x) := by
  obtain ⟨u,v,h⟩ := r.kernel (x - r.embed (r.eval x)) (by rw [map_sub,r.cancel,sub_self])
  apply sub_eq_zero.mp
  change W.fragment.q (Y.j x) - W.fragment.q (Y.j (r.embed (r.eval x))) = 0
  rw [← map_sub,← map_sub,h,map_add,map_mul,map_mul,map_add,map_mul,map_mul,
    Y.kill_neg _ r.neg_a,Y.kill_neg _ r.neg_b,zero_mul,zero_mul,add_zero]

theorem lift_onH (x : W.fragment.H0) : Y.lift (Y.onH x) = x := by
  obtain ⟨l,rfl⟩ := W.fragment.q_surjective x
  obtain ⟨⟨u,v⟩,rfl⟩ := Y.pair.surjective l
  rw [Y.pure,Y.onH_q,map_add,map_mul,Y.sign_j,Y.sign_j,Y.sign_z,map_add W.fragment.q,
    map_mul W.fragment.q,Y.quotient_z,map_add,mul_neg_one,mul_neg_one,map_neg,
    Y.along_fixed,Y.along_fixed]

def series : W.fragment.H0 ≃ₐ[k] O k :=
  AlgEquiv.ofAlgHom Y.onH Y.lift (AlgHom.ext Y.onH_lift) (AlgHom.ext Y.lift_onH)

#print axioms series
#print axioms onH_lift
#print axioms lift_onH
end Auslander
end HigherReconstruction.ResidueDual.Node
