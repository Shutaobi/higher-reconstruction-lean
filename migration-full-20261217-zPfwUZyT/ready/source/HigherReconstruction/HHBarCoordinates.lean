import HigherReconstruction.HHBarDG

/-!
# §4: strict multiplicative projection from the dg coordinates

No compatibility of an independently specified π with the products
of Q is required: the augmentation is forced by the degree-zero
projection already present on the suspension.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



namespace DGSide

variable (M) (L : Letters k A ≃ₗ[k] Q)
  (unit : L (Finsupp.single M.u 1) = 1)
  (binary : ∀ a b, L (M.m [a,b]) =
    koszulSign k (M.g a) • (L (Finsupp.single a 1) * L (Finsupp.single b 1)))
  (higher : ∀ w, 3 ≤ w.length → M.m w = 0)

noncomputable def coordProj : Q →ₗ[k] R := M.proj.comp L.symm.toLinearMap

theorem coordProj_apply (x : Letters k A) : coordProj M L (L x) = M.proj x :=
  congrArg M.proj (L.symm_apply_apply x)

include binary in
theorem coordProj_pair (a b : A) :
    coordProj M L (L (Finsupp.single a 1) * L (Finsupp.single b 1)) =
      coordProj M L (L (Finsupp.single a 1)) * coordProj M L (L (Finsupp.single b 1)) := by
  have e : L (Finsupp.single a 1) * L (Finsupp.single b 1) =
      koszulSign k (M.g a) • L (M.m [a,b]) := by
    rw [binary,sign_smul_involutive]
  rw [e,map_smul,coordProj_apply,coordProj_apply,coordProj_apply]
  by_cases h : M.g a = -1 ∧ M.g b = -1
  · rw [M.projPair a b h.1 h.2,h.1,sign_neg_one,neg_smul,one_smul,neg_neg]
  · have z : M.proj (M.m [a,b]) = 0 := by
      apply M.proj_kill
      intro c hc
      have hg := M.grade [a,b] (by simp) c hc
      have ha := M.nonpos a
      have hb := M.nonpos b
      simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hg
      omega
    rw [z,smul_zero]
    by_cases ha : M.g a = -1
    · rw [M.projGrade b (fun hb => h ⟨ha,hb⟩),mul_zero]
    · rw [M.projGrade a ha,zero_mul]

include binary in
theorem coordProj_mul (x y : Q) :
    coordProj M L (x*y) = coordProj M L x * coordProj M L y := by
  let π := coordProj M L
  have h : (((LinearMap.mul k Q).compl₁₂ L.toLinearMap L.toLinearMap).compr₂ π) =
      (LinearMap.mul k R).compl₁₂ (π.comp L.toLinearMap) (π.comp L.toLinearMap) := by
    apply ext_letter
    intro a
    apply ext_letter
    intro b
    exact coordProj_pair M L binary a b
  obtain ⟨u,rfl⟩ := L.surjective x
  obtain ⟨v,rfl⟩ := L.surjective y
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

noncomputable def fromCoordinates
    (unit : L (Finsupp.single M.u 1) = 1)
    (binary : ∀ a b, L (M.m [a,b]) =
       koszulSign k (M.g a) • (L (Finsupp.single a 1) * L (Finsupp.single b 1)))
    (higher : ∀ w, 3 ≤ w.length → M.m w = 0) : DGSide M Q where
  unsuspend := L
  π := AlgHom.ofLinearMap (coordProj M L)
    (by rw [← unit,coordProj_apply,M.projUnit]) (coordProj_mul M L binary)
  proj := coordProj_apply M L
  one := unit
  binary := binary
  higher := higher

theorem π_forced (P : DGSide M Q) (x : Q) : P.π x = coordProj M P.unsuspend x := by
  obtain ⟨y,rfl⟩ := P.unsuspend.surjective x
  rw [P.proj,coordProj_apply]

#print axioms coordProj_mul
#print axioms fromCoordinates
#print axioms π_forced
end DGSide
end HigherReconstruction.HHBarMap

