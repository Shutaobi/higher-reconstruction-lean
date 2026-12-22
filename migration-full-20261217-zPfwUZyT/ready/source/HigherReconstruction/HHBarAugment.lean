import HigherReconstruction.HHBarChains

/-!
# §4: the augmentation is a right-Q-equivariant chain map
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



theorem augment_inner (s : S) (w : List A) (q : Q) :
    augment P U ((s ⊗ₜ[k] M.b (word w)) ⊗ₜ[k] q) = 0 := by
  let φ := (augment P U).comp (middle (A:=A) s q)
  change φ (M.b (word w)) = 0
  rw [Model.b,insertionBar_word,map_list_sum]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨⟨l,m,r⟩,_,rfl⟩ := List.mem_map.mp hx
  apply linear_kill φ (P:=fun z => 1 ≤ z.length)
  · intro z hz
    cases z with
    | nil => simp at hz
    | cons a z => simp [φ]
  · apply Submodule.smul_mem
    exact atLeast_mul (atLeast_mul (atLeast_zero _) (atLeast_letter _)) (atLeast_zero _)

theorem augment_chainD (z : FreeTerm k A S Q) :
    augment P U (chainD P U z) = 0 := by
  have h : (augment P U).comp (chainD P U) = 0 := by
    apply free_ext
    intro s w q
    rw [LinearMap.comp_apply,LinearMap.zero_apply]
    cases w with
    | nil => simp [chainD_nil,P.π_dQ]
    | cons i r =>
      cases r using List.reverseRecOn with
      | nil =>
        rw [chainD_last P U s i [] [] i rfl q, map_add,map_sub,map_add,
          augment_inner,map_smul,map_smul]
        simp [P.proj,U.mul,degree,koszulSign]
      | append_singleton l b =>
        rw [chainD_last P U s i (l++[b]) (i::l) b rfl q, map_add,map_sub,map_add,
          augment_inner,map_smul,map_smul]
        simp
  exact LinearMap.congr_fun h z

theorem augment_mulQ (z : FreeTerm k A S Q) (r : Q) :
    augment P U (mulQ r z) = U.act (P.π r) (augment P U z) := by
  have h : (augment P U).comp (mulQ r) = (U.act (P.π r)).comp (augment P U) := by
    apply free_ext
    intro s w q
    cases w <;> simp [U.mul]
  exact LinearMap.congr_fun h z

#print axioms augment_chainD
#print axioms augment_mulQ
end HigherReconstruction.HHBarMap

