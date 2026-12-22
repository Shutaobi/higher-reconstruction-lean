import HigherReconstruction.NBSplit

/-!
# Local freeness by induction on the number of diagonal terms
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {D Y ι : Type u} [CommRing D] [AddCommGroup Y] [Module D Y]

theorem eliminate (s : Finset ι) (i : ι) (f : ι → Y →ₗ[D] D) (v : ι → Y)
    (h : ∀ y, f i y • v i + ∑ j ∈ s, f j y • v j = y)
    (a : D) (ha : a * (1 - f i (v i)) = 1) :
    ∃ g : ι → Y →ₗ[D] D, ∀ y, ∑ j ∈ s, g j y • v j = y := by
  have e : ∑ j ∈ s, f j (v i) • v j = (1 - f i (v i)) • v i := by
    rw [sub_smul,one_smul,eq_sub_iff_add_eq',h]
  refine ⟨fun j => ((a * f j (v i)) • f i) + f j,fun y => ?_⟩
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib]
  refine Eq.trans (congrArg (· + ∑ j ∈ s, f j y • v j) ?_) (h y)
  calc
    _ = (f i y * a) • ∑ j ∈ s, f j (v i) • v j := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [←mul_smul,mul_comm (a * _),mul_assoc]
    _ = _ := by rw [e,←mul_smul,mul_assoc,ha,mul_one]

theorem frame_free [IsLocalRing D] (s : Finset ι) :
    ∀ (Z : Type u) [AddCommGroup Z] [Module D Z]
      (f : ι → Z →ₗ[D] D) (v : ι → Z), (∀ y, ∑ j ∈ s, f j y • v j = y) → Module.Free D Z := by
  induction s using Finset.induction_on with
  | empty =>
    intro Z _ _ f v h
    simp only [Finset.sum_empty] at h
    letI : Subsingleton Z := ⟨fun x y => (h x).symm.trans (h y)⟩
    exact Module.Free.of_subsingleton _ _
  | @insert i s hi ih =>
    intro Z _ _ f v h
    simp only [Finset.sum_insert hi] at h
    rcases isUnit_or_isUnit_one_sub_self (f i (v i)) with a|a
    · obtain ⟨b,hb⟩ := a.exists_left_inv
      have e : f i (b • v i) = 1 := (map_smul (f i) _ _).trans hb
      let P := project (f i) (b • v i) e
      have hz : P (v i) = 0 := project_kill (f i) (v i) b hb
      haveI : Module.Free D (LinearMap.ker (f i)) := by
        apply ih _ (fun j => (f j).comp (LinearMap.ker (f i)).subtype) (fun j => P (v j))
        intro z
        have eq := congrArg P (h z.val)
        rw [map_add,map_smul,hz,smul_zero,zero_add,map_sum,project_mem] at eq
        simp only [map_smul] at eq
        exact eq
      exact Module.Free.of_equiv (split (f i) (b • v i) e).symm
    · obtain ⟨b,hb⟩ := a.exists_left_inv
      obtain ⟨g,hg⟩ := eliminate s i f v h b hb
      exact ih _ g v hg

#print axioms eliminate
#print axioms frame_free
end HigherReconstruction.FiniteQuotient.Recognition
