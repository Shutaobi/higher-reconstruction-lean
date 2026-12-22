import HigherReconstruction.DiagonalIntegerSign

/-!
# The mixed factorization in the Hom model

Y = Hom_S(K_y,K_z) has differential D_z f − parity(f) D_y.
Left creation kills z; twisted right creation kills y. These are
identities on the actual operators, with the sign of the right
homotopy determined by the Hom differential.
-/

namespace HigherReconstruction.DiagonalMixed
noncomputable section
open CompletedDiagonalOperators FormalDiagonalHessian DiagonalWeights ExteriorFiniteBasis

section Operators
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def mixed (p q : Ops R V) : Module.End R (Ops R V) :=
  LinearMap.mulLeft R p - (LinearMap.mulRight R q).comp parity.toLinearMap

def left (v : V) : Module.End R (Ops R V) := LinearMap.mulLeft R (wedge v)
def right (v : V) : Module.End R (Ops R V) :=
  (LinearMap.mulRight R (wedge v)).comp parity.toLinearMap

theorem mixed_apply (p q f : Ops R V) : mixed p q f = p*f - parity f*q := rfl
theorem left_apply (v : V) (f : Ops R V) : left v f = wedge v*f := rfl
theorem right_apply (v : V) (f : Ops R V) : right v f = parity f*wedge v := rfl

theorem mixed_square (p q : Ops R V) (a b : R)
    (hp : parity p = -p) (hq : parity q = -q)
    (h1 : p*p = scalar a) (h2 : q*q = scalar b) (f : Ops R V) :
    mixed p q (mixed p q f) = (a-b) • f := by
  simp only [mixed_apply,map_sub,map_mul,hp,hq,parity_twice]
  calc
    _ = (p*p)*f - f*(q*q) := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        map_neg]
      abel
    _ = _ := by
      rw [h1,h2]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sub_apply,Module.End.mul_apply,scalar_apply,map_smul,
        LinearMap.smul_apply,sub_smul]

theorem left_homotopy (p q : Ops R V) (v : V) (a : R)
    (h : delta p (wedge v) = scalar a) (f : Ops R V) :
    mixed p q (left v f) + left v (mixed p q f) = a • f := by
  rw [delta_apply,parity_wedge] at h
  simp only [mixed_apply,left_apply,map_mul,parity_wedge]
  calc
    _ = (p*wedge v - (-wedge v)*p)*f := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.add_apply, map_sub]
      abel
    _ = _ := by
      rw [h]
      exact LinearMap.ext fun x => scalar_apply a (f x)

theorem right_homotopy (p q : Ops R V) (v : V) (a : R)
    (hp : parity p = -p) (hq : parity q = -q)
    (h : delta q (wedge v) = scalar a) (f : Ops R V) :
    mixed p q (right v f) + right v (mixed p q f) = a • f := by
  rw [delta_apply,parity_wedge] at h
  simp only [mixed_apply,right_apply,map_mul,parity_wedge,map_sub,hp,hq,parity_twice]
  calc
    _ = f*(q*wedge v - (-wedge v)*q) := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.add_apply, map_neg, map_sub]
      abel
    _ = _ := by
      rw [h]
      apply LinearMap.ext
      intro x
      rw [Module.End.mul_apply,scalar_apply,map_smul,LinearMap.smul_apply]

end Operators

variable {A I : Type*} [CommRing A] [Fintype I]
abbrev W (A I : Type*) [CommRing A] := I → Periodic A
abbrev End (A I : Type*) [CommRing A] := Ops (Periodic A) (W A I)
abbrev wt (n : ℤ) (f : End A I) := degree (exteriorPiBasis (Periodic A) I)
  (weight (Fintype.card I)) n f

theorem parity_wt (n : ℤ) (f : End A I) (h : wt n f) : wt n (parity f) := by
  rw [parity_twist n _ h,twist]
  split
  · exact h
  · exact h.neg

theorem mixed_wt (p q : End A I) (hp : wt 1 p) (hq : wt 1 q)
    (n : ℤ) (f : End A I) (hf : wt n f) : wt (n+1) (mixed p q f) := by
  have h := hp.mul hf
  rw [add_comm 1 n] at h
  exact h.sub ((parity_wt n f hf).mul hq)

theorem wedge_wt (x : W A I) (hx : ∀ i, Mono 0 (x i)) : wt (-1) (wedge x) := by
  let u : Periodic A := AddMonoidAlgebra.single 1 1
  let v : Periodic A := AddMonoidAlgebra.single (-1) 1
  have hu : Mono 2 u := Mono.single _ _ (by decide)
  have hv : Mono (-2) v := Mono.single _ _ (by decide)
  have h : wt 1 (factorization 0 (u • x)) := factorization_pi _ _
    (fun _ _ => Mono.zero _) (fun i => hu.mul (hx i))
  rw [factorization,map_zero,zero_add,map_smul] at h
  have hh := degree.scalar hv h
  have he : v*u = 1 := by
    unfold v u
    rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,one_mul]
    rfl
  rw [← mul_smul,he,one_smul] at hh
  exact hh

theorem left_wt (x : W A I) (hx : ∀ i, Mono 0 (x i)) (n : ℤ) (f : End A I) (hf : wt n f) :
    wt (n-1) (left x f) := by
  have h := (wedge_wt x hx).mul hf
  rw [show (-1:ℤ)+n=n-1 by omega] at h
  exact h

theorem right_wt (x : W A I) (hx : ∀ i, Mono 0 (x i)) (n : ℤ) (f : End A I) (hf : wt n f) :
    wt (n-1) (right x f) := by
  have h := (parity_wt n f hf).mul (wedge_wt x hx)
  rw [← sub_eq_add_neg] at h
  exact h

#print axioms mixed_square
#print axioms left_homotopy
#print axioms right_homotopy
#print axioms wedge_wt

end
end HigherReconstruction.DiagonalMixed

