import HigherReconstruction.MoserJacobian
import HigherReconstruction.MoserJetAlgebra

/-!
# Actual closed Jacobian ideal as finite-weight limits of polynomial products

The proof treats the closed ideal as an intersection of closed two-sided
ideals and constructs the competing closure of the algebraic span of
completed two-sided products. Truncation equality is then literal
equality of every retained homogeneous component.
-/

noncomputable section
namespace HigherReconstruction.Moser

open Finset

variable {k X : Type*} [Field k] [Fintype X] [DecidableEq X]
variable {w : X → ℕ}

def algebraicJac (w : X → ℕ) (W : Series k X) : Submodule k (Series k X) :=
  Submodule.span k {P | ∃ i a b, Graded w a ∧ Graded w b ∧
    P = times (times a (dCyc w i W)) b}

omit [Fintype X] in
theorem algebraicJac_twoSided {W : Series k X} (hW : Graded w W) :
    TwoSided w (algebraicJac w W) where
  graded := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P h =>
      obtain ⟨i,a,b,ha,hb,rfl⟩ := h
      exact (ha.times (dCyc_graded i hW)).times hb
    | zero => exact fun _ => Submodule.zero_mem _
    | add P Q _ _ hP hQ => exact fun d => (homogeneous k w d).add_mem (hP d) (hQ d)
    | smul c P _ hP => exact fun d => (homogeneous k w d).smul_mem c (hP d)
  left := by
    intro P Q hP hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨i,a,b,ha,hb,rfl⟩ := hQ
      apply Submodule.subset_span
      refine ⟨i,times P a,b,hP.times ha,hb,?_⟩
      rw [← times_assoc, ← times_assoc]
    | zero =>
      rw [show times P (0 : Series k X) = 0 from by funext d; simp [times]]
      exact Submodule.zero_mem _
    | add Q R _ _ hQ hR =>
      rw [show times P (Q+R) = times P Q + times P R from by
        funext d; simp only [times, Pi.add_apply, map_add, sum_add_distrib]]
      exact Submodule.add_mem _ hQ hR
    | smul c Q _ hQ =>
      rw [show times P (c • Q) = c • times P Q from by
        funext d; simp only [times, Pi.smul_apply, map_smul, smul_sum]]
      exact Submodule.smul_mem _ _ hQ
  right := by
    intro P Q hP hQ
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨i,a,b,ha,hb,rfl⟩ := hP
      exact Submodule.subset_span ⟨i,a,times b Q,ha,hb.times hQ,times_assoc _ _ _⟩
    | zero =>
      rw [show times (0 : Series k X) Q = 0 from by funext d; simp [times]]
      exact Submodule.zero_mem _
    | add P R _ _ hP hR =>
      rw [show times (P+R) Q = times P Q + times R Q from by
        funext d; simp only [times, Pi.add_apply, map_add, LinearMap.add_apply, sum_add_distrib]]
      exact Submodule.add_mem _ hP hR
    | smul c P _ hP =>
      rw [show times (c • P) Q = c • times P Q from by
        funext d; simp only [times, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_sum]]
      exact Submodule.smul_mem _ _ hP

def weightClose (w : X → ℕ) (I : Submodule k (Series k X)) : Submodule k (Series k X) where
  carrier := {P | Graded w P ∧ WeightApprox I P}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩⟩
  add_mem' := by
    rintro P Q ⟨hP,p⟩ ⟨hQ,q⟩
    refine ⟨fun d => (homogeneous k w d).add_mem (hP d) (hQ d), fun N => ?_⟩
    obtain ⟨P',hP',eP⟩ := p N
    obtain ⟨Q',hQ',eQ⟩ := q N
    exact ⟨P'+Q',I.add_mem hP' hQ',fun d h => congrArg₂ (·+·) (eP d h) (eQ d h)⟩
  smul_mem' := by
    rintro a P ⟨hP,p⟩
    refine ⟨fun d => (homogeneous k w d).smul_mem a (hP d), fun N => ?_⟩
    obtain ⟨P',hP',eP⟩ := p N
    exact ⟨a • P',I.smul_mem a hP',fun d h => congrArg (fun q => a • q) (eP d h)⟩

omit [Fintype X] [DecidableEq X] in
theorem left_weightApprox {I : Submodule k (Series k X)} (hI : TwoSided w I)
    {P Q : Series k X} (hP : Graded w P) (hQ : WeightApprox I Q) :
    WeightApprox I (times P Q) := by
  intro N
  obtain ⟨Q',hQ',e⟩ := hQ N
  refine ⟨times P Q',hI.left _ _ hP hQ',fun d hd => ?_⟩
  unfold times
  apply Finset.sum_congr rfl
  intro ij hm
  rw [e ij.2]
  have h := Finset.mem_antidiagonal.mp hm
  omega

omit [Fintype X] [DecidableEq X] in
theorem right_weightApprox {I : Submodule k (Series k X)} (hI : TwoSided w I)
    {P Q : Series k X} (hP : WeightApprox I P) (hQ : Graded w Q) :
    WeightApprox I (times P Q) := by
  intro N
  obtain ⟨P',hP',e⟩ := hP N
  refine ⟨times P' Q,hI.right _ _ hP' hQ,fun d hd => ?_⟩
  unfold times
  apply Finset.sum_congr rfl
  intro ij hm
  rw [e ij.1]
  have h := Finset.mem_antidiagonal.mp hm
  omega

omit [DecidableEq X] in
theorem weightClose_ideal {I : Submodule k (Series k X)}
    (hw : ∀ i, 0 < w i) (hI : TwoSided w I) : ClosedIdeal w (weightClose w I) where
  graded := fun _ h => h.1
  left := fun _ _ ha hb => ⟨ha.times hb.1,left_weightApprox hI ha hb.2⟩
  right := fun _ _ ha hb => ⟨ha.1.times hb,right_weightApprox hI ha.2 hb⟩
  closed := by
    intro P hP h
    refine ⟨hP, fun N => ?_⟩
    obtain ⟨Q,hQ,eq⟩ :=
      (approx_iff hw (fun _ (hq : _ ∈ weightClose w I) => hq.1) hP).mp h N
    obtain ⟨Q',hQ',eq'⟩ := hQ.2 N
    exact ⟨Q',hQ',fun d hd => (eq' d hd).trans (eq d hd)⟩

theorem jac_eq_weightClose {W : Series k X} (hw : ∀ i, 0 < w i)
    (hW : Graded w W) : jac w W = weightClose w (algebraicJac w W) := by
  have hA := algebraicJac_twoSided hW
  apply le_antisymm
  · apply jac_le (weightClose_ideal hw hA)
    intro i
    have hd : Graded w (dCyc w i W) := dCyc_graded i hW
    have hm : dCyc w i W ∈ algebraicJac w W := by
      apply Submodule.subset_span
      let E : InverseLimit.Finished k X w := InverseLimit.fUnit
      let P : InverseLimit.Finished k X w := ⟨dCyc w i W, hd⟩
      refine ⟨i,E.val,E.val,E.property,E.property,?_⟩
      exact congrArg Subtype.val ((InverseLimit.f_mul_one (InverseLimit.fMul E P)).trans
        (InverseLimit.f_one_mul P)).symm
    exact ⟨hd, fun _ => ⟨_,hm,fun _ _ => rfl⟩⟩
  · intro P hp
    have hj := jac_closed w W
    have ha : algebraicJac w W ≤ jac w W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,a,b,ha,hb,rfl⟩
      exact hj.right _ _ (hj.left _ _ ha (jac_contains hW i)) hb
    apply hj.closed _ hp.1
    apply (approx_iff hw hj.graded hp.1).mpr
    intro N
    obtain ⟨Q,hQ,e⟩ := hp.2 N
    exact ⟨Q,ha hQ,e⟩

theorem jac_trunc_lift {W : Series k X} (hw : ∀ i, 0 < w i) (hW : Graded w W)
    {P : InverseLimit.Finished k X w} (hP : P.val ∈ jac w W) (n : ℕ) :
    ∃ Q : InverseLimit.Finished k X w,
      Q.val ∈ algebraicJac w W ∧ InverseLimit.trunc n Q = InverseLimit.trunc n P := by
  rw [jac_eq_weightClose hw hW] at hP
  obtain ⟨Q,hQ,e⟩ := hP.2 n
  refine ⟨⟨Q,(algebraicJac_twoSided hW).graded _ hQ⟩,hQ,?_⟩
  exact Subtype.ext (funext fun d => e d d.isLt)

/-- Multiplication by a fixed augmented completed series makes no
closure error after a finite projection: each occurrence of an element of
the closed Jacobian ideal can be replaced by a finite algebraic sum with
exactly the same coefficients in the chosen finite jet. -/
theorem ni_jac_trunc_lift {W P : Series k X} (hw : ∀ i, 0 < w i)
    (hW : Graded w W) (hP : P ∈ nI w (jac w W)) (n : ℕ) :
    ∃ Q ∈ nI w (algebraicJac w W), ∀ d < n, Q d = P d := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a,b,ha,ha0,hb,rfl⟩ := hP
    rw [jac_eq_weightClose hw hW] at hb
    obtain ⟨b',hb',e⟩ := hb.2 n
    refine ⟨times a b', Submodule.subset_span ⟨a,b',ha,ha0,hb',rfl⟩, fun d hd => ?_⟩
    unfold times
    apply Finset.sum_congr rfl
    intro ij hi
    rw [e ij.2]
    have hsum := Finset.mem_antidiagonal.mp hi
    omega
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
  | add P R _ _ hP hR =>
    obtain ⟨P',hP',eP⟩ := hP
    obtain ⟨R',hR',eR⟩ := hR
    exact ⟨P'+R', Submodule.add_mem _ hP' hR',fun d h => congrArg₂ (·+·) (eP d h) (eR d h)⟩
  | smul a P _ hP =>
    obtain ⟨P',hP',eP⟩ := hP
    exact ⟨a • P', Submodule.smul_mem _ a hP',fun d h => congrArg (fun p => a • p) (eP d h)⟩

#print axioms algebraicJac_twoSided
#print axioms weightClose_ideal
#print axioms jac_eq_weightClose
#print axioms jac_trunc_lift
#print axioms ni_jac_trunc_lift

end HigherReconstruction.Moser
