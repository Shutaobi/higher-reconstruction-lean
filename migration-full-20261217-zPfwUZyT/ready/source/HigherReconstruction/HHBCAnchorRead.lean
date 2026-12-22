import HigherReconstruction.HHBCAnchorPath
/-! Reading the graded marked bar adapter at its actual Taylor columns. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k A B : Type u} [Field k] {g : A → ℤ} {h : B → ℤ}

theorem word_read_grade (f : List A → Letters k B)
    (p : ∀ i, (project h i).comp (expand f) = (expand f).comp (project g i)) :
    Graded g h f := by
  intro w hn b hb
  have hw : word w ∈ Homogeneous k g (degree g w) := by
    change word w ∈ Supported k (fun l => degree g l = degree g w)
    exact supported_word rfl
  have e := LinearMap.congr_fun (p (degree g w)) (word w)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,project_grade _ hw,if_pos rfl] at e
  have c := congrArg (fun t : Words k B => t (FreeMonoid.of b)) e
  change (Finsupp.filter _ (expand f (word w))) (FreeMonoid.of b) =
    (expand f (word w)) (FreeMonoid.of b) at c
  rw [Finsupp.filter_apply] at c
  split at c
  · rename_i eq
    simpa only [FreeMonoid.toList_of,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using eq
  · have nz := Finsupp.mem_support_iff.mp hb
    apply False.elim
    apply nz
    have q := congrArg (fun t : Letters k B => t b)
      (show corestrict (expand f (word w)) = f w by
        rw [← LinearMap.comp_apply,corestrict_expand,taylor_word]
        cases w with
        | nil => exact (hn rfl).elim
        | cons => rfl)
    change corestrict (expand f (word w)) b = (f w) b at q
    rw [corestrict_coeff,coeff_eval] at q
    exact q.symm.trans c.symm

#print axioms word_read_grade
end HigherReconstruction.HHPrimitive.Anchor
end
