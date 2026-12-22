import HigherReconstruction.HHBarDegeneracy

/-!
# §4: an actual normalized right-Q bar complex and its underlying contraction

The normalization, differential and contracting homotopy below are induced
from explicit tensor maps. Exactness is derived and not provided by a
resolution hypothesis. The right action is dg-compatible, and ε respects
it. Neither the splitting ι nor h is asserted to commute with this action.
This file makes no claim that exactness alone implies K-projectivity.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



noncomputable def normalD : NormalTerm M S Q →ₗ[k] NormalTerm M S Q :=
  (degenerate M S Q).mapQ _ (chainD P U) (degenerate_D P U)

noncomputable def normalH : NormalTerm M S Q →ₗ[k] NormalTerm M S Q :=
  (degenerate M S Q).mapQ _ (extraDegeneracy P) (degenerate_h P)

noncomputable def normalAct (M : Model k A R) (q : Q) : NormalTerm M S Q →ₗ[k] NormalTerm M S Q :=
  (degenerate M S Q).mapQ _ (mulQ q) (degenerate_mul M q)

noncomputable def normalAug : NormalTerm M S Q →ₗ[k] S :=
  (degenerate M S Q).liftQ (augment P U) (degenerate_augment P U)

noncomputable def normalInc (M : Model k A R) : S →ₗ[k] NormalTerm M S Q :=
  (degenerate M S Q).mkQ.comp inclusion

def normalWeight (S : Type*) [AddCommGroup S] [Module k S] (n : ℤ) :
    Submodule k (NormalTerm M S Q) :=
  (chainWeight P S n).map (degenerate M S Q).mkQ

@[simp] theorem normalD_mk (z : FreeTerm k A S Q) :
    normalD P U ((degenerate M S Q).mkQ z) = (degenerate M S Q).mkQ (chainD P U z) := rfl

@[simp] theorem normalH_mk (z : FreeTerm k A S Q) :
    normalH P ((degenerate M S Q).mkQ z) = (degenerate M S Q).mkQ (extraDegeneracy P z) := rfl

@[simp] theorem normalAct_mk (M : Model k A R) (z : FreeTerm k A S Q) (r : Q) :
    normalAct M r ((degenerate M S Q).mkQ z) = (degenerate M S Q).mkQ (mulQ r z) := rfl

@[simp] theorem normalAug_mk (z : FreeTerm k A S Q) :
    normalAug P U ((degenerate M S Q).mkQ z) = augment P U z := rfl

theorem normalD_grade {n : ℤ} {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) :
    normalD P U z ∈ normalWeight P S (n+1) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨chainD P U x,chainD_grade P U hx,rfl⟩

theorem normalH_grade {n : ℤ} {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) :
    normalH P z ∈ normalWeight P S (n-1) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨extraDegeneracy P x,chainH_grade P hx,rfl⟩

theorem normalInc_grade (s : S) : normalInc M s ∈ normalWeight P S 0 := by
  refine ⟨inclusion s,?_,rfl⟩
  simpa [degree] using weight_one P s []

theorem normalAug_grade {n : ℤ} (ne : n ≠ 0) {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) :
    normalAug P U z = 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [normalAug_mk]
  have h : chainWeight P S n ≤ LinearMap.ker (augment P U) := by
    apply Submodule.span_le.mpr
    rintro x ⟨s,w,a,ha,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,augment_word]
    cases w with
    | nil =>
      have hna : M.g a ≠ -1 := by intro e; exact ne (by simpa [degree,e] using ha.symm)
      simp [P.proj,M.projGrade a hna]
    | cons => simp
  exact h hx

theorem normalD_act {n : ℤ} {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) (q : Q) :
    normalD P U (normalAct M q z) =
    normalAct M q (normalD P U z) + koszulSign k n • normalAct M (P.dQ q) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [normalAct_mk,normalD_mk,chainD_mul P U hx,map_add,map_smul]
  rfl

theorem normalAug_act (z : NormalTerm M S Q) (q : Q) :
    normalAug P U (normalAct M q z) = U.act (P.π q) (normalAug P U z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ z => exact augment_mulQ P U z q

theorem normalD_sq (z : NormalTerm M S Q) : normalD P U (normalD P U z) = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    change (degenerate M S Q).mkQ (((chainD P U).comp (chainD P U)) z) = 0
    rw [chainD_sq,LinearMap.zero_apply,map_zero]

theorem normalAug_D (z : NormalTerm M S Q) : normalAug P U (normalD P U z) = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | _ z => exact augment_chainD P U z

theorem normalD_Inc (s : S) : normalD P U (normalInc M s) = 0 := by
  change (degenerate M S Q).mkQ (chainD P U (inclusion s)) = 0
  rw [chainD_inclusion,map_zero]

theorem normalAug_Inc (s : S) : normalAug P U (normalInc M s) = s :=
  augment_inclusion P U s

theorem normal_contraction (z : NormalTerm M S Q) :
    normalD P U (normalH P z) + normalH P (normalD P U z) = z - normalInc M (normalAug P U z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    have h := congrArg (degenerate M S Q).mkQ (contraction_raw P U z)
    rw [map_add,map_sub] at h
    exact h

theorem normal_primitive (z : NormalTerm M S Q) (cycle : normalD P U z = 0)
    (aug : normalAug P U z = 0) : normalD P U (normalH P z) = z := by
  have h := normal_contraction P U z
  rwa [cycle,aug,map_zero,map_zero,add_zero,sub_zero] at h

theorem normal_exact {n : ℤ} {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) :
    (normalD P U z = 0 ∧ normalAug P U z = 0) ↔
      ∃ y ∈ normalWeight P S (n-1), normalD P U y = z := by
  constructor
  · rintro ⟨cycle,aug⟩
    exact ⟨normalH P z,normalH_grade P hz,normal_primitive P U z cycle aug⟩
  · rintro ⟨y,_,rfl⟩
    exact ⟨normalD_sq P U y,normalAug_D P U y⟩

theorem normal_exact_off_zero {n : ℤ} (ne : n ≠ 0) {z : NormalTerm M S Q}
    (hz : z ∈ normalWeight P S n) (cycle : normalD P U z = 0) :
    ∃ y ∈ normalWeight P S (n-1), normalD P U y = z :=
  (normal_exact P U hz).mp ⟨cycle,normalAug_grade P U ne hz⟩

theorem normal_quasi : Quasi (normalD P U) 0 (normalAug P U) where
  inj z cycle _ aug := ⟨normalH P z,(normal_primitive P U z cycle aug).symm⟩
  surj s _ := ⟨normalInc M s,normalD_Inc P U s,0,by simp [normalAug_Inc]⟩

theorem normal_comm : (0 : S →ₗ[k] S).comp (normalAug P U) =
    (normalAug P U).comp (normalD P U) := by
  apply LinearMap.ext
  intro z
  exact (normalAug_D P U z).symm

theorem normal_bijective : Function.Bijective (Unary.onH (normal_comm P U)) :=
  (Unary.bijective_iff _).mpr (normal_quasi P U)

#print axioms normalD_sq
#print axioms normalD_act
#print axioms normal_contraction
#print axioms normal_exact
#print axioms normal_exact_off_zero
#print axioms normal_bijective

end HigherReconstruction.HHBarMap

