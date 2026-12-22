import HigherReconstruction.HHBarHomotopy
import HigherReconstruction.HHBarAugment

/-!
# §4: cohomological grading of the actual augmented bar

A suspended word has degree the sum of its letter weights, whereas
the final unshifted Q factor contributes one more than its letter's
weight. The extra degeneracy lowers the resulting degree by one.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



def chainWeight (S : Type*) [AddCommGroup S] [Module k S] (n : ℤ) :
    Submodule k (FreeTerm k A S Q) :=
  Submodule.span k {z | ∃ (s : S) (w : List A) (a : A),
     degree M.g w + (M.g a + 1) = n ∧
     z = (s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)}

theorem weight_atom (s : S) (w : List A) (a : A) :
    ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)) ∈
      chainWeight P S (degree M.g w + (M.g a + 1)) :=
  Submodule.subset_span ⟨s,w,a,rfl,rfl⟩

theorem weight_one (s : S) (w : List A) :
    ((s ⊗ₜ[k] word w) ⊗ₜ[k] (1:Q)) ∈ chainWeight P S (degree M.g w) := by
  simpa only [M.unitGrade,neg_add_cancel, add_zero, P.one] using weight_atom P s w M.u

theorem weight_terminal (s : S) (w : List A) (x : Letters k A) (j : ℤ)
    (hx : ∀ i ∈ x.support, M.g i = j) :
    ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend x) ∈ chainWeight P S (degree M.g w + (j+1)) := by
  let F := (TensorProduct.mk k (S ⊗[k] Words k A) Q (s ⊗ₜ[k] word w)).comp P.unsuspend.toLinearMap
  change F x ∈ _
  have e : x = x.sum (fun a r => r • Finsupp.single a 1) := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [e,map_finsuppSum,Finsupp.sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul,← hx i hi]
  exact Submodule.smul_mem _ _ (weight_atom P s w i)

theorem weight_inner (s : S) (x : Words k A) (j : ℤ) (hx : x ∈ Homogeneous k M.g j) (a : A) :
    ((s ⊗ₜ[k] x) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)) ∈
       chainWeight P S (j + (M.g a + 1)) := by
  let N := chainWeight P S (j+(M.g a + 1))
  let φ := N.mkQ.comp (middle s (P.unsuspend (Finsupp.single a 1)))
  rw [← Submodule.Quotient.mk_eq_zero]
  apply linear_kill φ (P:=fun u => degree M.g u = j) _ hx
  intro u hu
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  unfold N
  rw [← hu]
  exact weight_atom P s u a

theorem weight_dQ (s : S) (w : List A) (a : A) :
    ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.dQ (P.unsuspend (Finsupp.single a 1))) ∈
      chainWeight P S (degree M.g w + (M.g a + 1) + 1) := by
  rw [P.dQ_apply,Model.d₁,unary_single,TensorProduct.tmul_neg,add_assoc (degree M.g w)]
  apply Submodule.neg_mem
  apply weight_terminal
  intro i hi
  simpa [degree] using M.grade [a] (by simp) i hi

theorem weight_product (s : S) (l : List A) (b a : A) :
    ((s ⊗ₜ[k] word l) ⊗ₜ[k] (P.unsuspend (Finsupp.single b 1) * P.unsuspend (Finsupp.single a 1))) ∈
      chainWeight P S (degree M.g (l++[b]) + (M.g a + 1) + 1) := by
  have h : P.unsuspend (Finsupp.single b 1) * P.unsuspend (Finsupp.single a 1) =
      koszulSign k (M.g b) • P.unsuspend (M.m [b,a]) := by
    rw [P.binary,sign_smul_involutive]
  have he : degree M.g (l++[b]) + (M.g a + 1) + 1 =
      degree M.g l + (degree M.g [b,a]+1+1) := by
    rw [degree_append]
    simp [degree]
    omega
  rw [h,TensorProduct.tmul_smul,he]
  exact Submodule.smul_mem _ _ (weight_terminal P s l _ _ (M.grade [b,a] (by simp)))

theorem chainD_atom_weight (s : S) (w : List A) (a : A) :
    chainD P U ((s ⊗ₜ[k] word w) ⊗ₜ[k] P.unsuspend (Finsupp.single a 1)) ∈
      chainWeight P S (degree M.g w + (M.g a + 1) + 1) := by
  cases w with
  | nil => rw [chainD_nil]; exact weight_dQ P s [] a
  | cons i r =>
    obtain ⟨l,b,e⟩ : ∃ l b, i::r=l++[b] := by
      cases r using List.reverseRecOn with
      | nil => exact ⟨[],i,rfl⟩
      | append_singleton l b => exact ⟨i::l,b,rfl⟩
    rw [chainD_last P U s i r l b e]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      (Submodule.smul_mem _ _ (weight_dQ P s (i::r) a))
    · rw [show degree M.g (i::r)+(M.g a + 1)+1 =
          degree M.g (i::r)+1+(M.g a+1) by omega]
      exact weight_inner P s _ _ (b_grade M _) a
    · by_cases hi : M.g i = -1
      · rw [show degree M.g (i::r)+(M.g a + 1)+1 = degree M.g r+(M.g a+1) by
          simp only [degree,List.map_cons,List.sum_cons,hi]; omega]
        exact weight_atom P _ r a
      · simp [M.projGrade i hi]
    · rw [e]
      exact Submodule.smul_mem _ _ (weight_product P s l b a)

theorem chainD_grade {n : ℤ} {z : FreeTerm k A S Q} (hz : z ∈ chainWeight P S n) :
    chainD P U z ∈ chainWeight P S (n+1) := by
  have h : chainWeight P S n ≤ (chainWeight P S (n+1)).comap (chainD P U) := by
    apply Submodule.span_le.mpr
    rintro z ⟨s,w,a,rfl,rfl⟩
    exact chainD_atom_weight P U s w a
  exact h hz

theorem chainH_grade {n : ℤ} {z : FreeTerm k A S Q} (hz : z ∈ chainWeight P S n) :
    extraDegeneracy P z ∈ chainWeight P S (n-1) := by
  have h : chainWeight P S n ≤ (chainWeight P S (n-1)).comap (extraDegeneracy P) := by
    apply Submodule.span_le.mpr
    rintro z ⟨s,w,a,rfl,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,h_letter]
    have hw : degree M.g w + (M.g a+1)-1 = degree M.g (w++[a]) := by
      rw [degree_append]; simp [degree]; omega
    rw [hw]
    exact Submodule.smul_mem _ _ (weight_one P s _)
  exact h hz

#print axioms chainD_grade
#print axioms chainH_grade
end HigherReconstruction.HHBarMap

