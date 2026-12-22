import HigherReconstruction.HHBarRecursion
import HigherReconstruction.HHBarTarget

/-!
# §4: K-projectivity of the normalized right-Q bar

For every acyclic dg target, in every degree, a closed homogeneous
right-Q-linear map out of the normalized bar is an actual boundary.
The primitive is right-Q-linear; it is not the k-linear extra degeneracy.
It uses the ground field to lift cycles and strict increase in generator
weight to solve the equation recursively. No K-projectivity theorem or
semifree-resolution comparison is an input.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



namespace Target
open Normal

variable {P} (V : Target P T) (acyclic : V.Acyclic)
  (p : ℤ) (F : NormalTerm M S Q →ₗ[k] T)

/-- Standard differential δF − (−1)^p F D on maps to any dg target. -/
noncomputable def differential : NormalTerm M S Q →ₗ[k] T :=
  V.δ.comp F - koszulSign k p • F.comp (normalD P U)

theorem differential_apply (z : NormalTerm M S Q) :
    V.differential U p F z = V.δ (F z) - koszulSign k p • F (normalD P U z) := rfl

noncomputable def primitive : NormalTerm M S Q →ₗ[k] T :=
  recMap P U V.action F (koszulSign k p) (fun j => V.split acyclic (j+p))

theorem primitive_eq (s : S) (w : List A) :
    V.primitive U acyclic p F (freeGen M w s) =
      V.split acyclic (degree M.g w + p)
        (F (freeGen M w s) - koszulSign k p •
          V.primitive U acyclic p F (normalD P U (freeGen M w s))) :=
  recMap_eq P U V.action F _ _ s w

theorem primitive_hom : V.Hom (p-1) (V.primitive U acyclic p F) := by
  apply V.hom_of_freeGen
  · exact recMap_right P U V.action F _ _
  · intro s w
    rw [primitive_eq,← add_sub_assoc]
    exact V.split_grade acyclic _ _

theorem fill_right {p : ℤ} {F G : NormalTerm M S Q →ₗ[k] T}
    (hF : V.Hom p F) (hG : V.Hom (p-1) G) (s : S) (w : List A) (q : Q)
    (h : V.δ (G (freeGen M w s)) + koszulSign k p • G (normalD P U (freeGen M w s)) =
          F (freeGen M w s)) :
    V.δ (G (tensor M s w q)) + koszulSign k p • G (normalD P U (tensor M s w q)) =
      F (tensor M s w q) := by
  have ht (r : Q) : G (tensor M s w r) = V.action.act r (G (freeGen M w s)) := by
    rw [← act_freeGen,hG.1]
  have ft : F (tensor M s w q) = V.action.act q (F (freeGen M w s)) := by
    rw [← act_freeGen,hF.1]
  have hs : koszulSign k (degree M.g w + (p-1)) =
      -(koszulSign k p * koszulSign k (degree M.g w)) := by
    rw [← koszulSign_add,← neg_neg (koszulSign k (degree M.g w+(p-1))),neg_sign,
      show degree M.g w+(p-1)+1 = p+degree M.g w by omega]
  rw [ht,ft,V.leibniz _ _ (hG.2 _ _ (freeGen_grade P s w)),tensor_D,
    map_add,hG.1,map_smul,ht,smul_add,hs,neg_smul,← smul_smul,← h,map_add,map_smul]
  abel

theorem fill_tensor (hF : V.Hom p F) (closed : ∀ z, V.δ (F z) = koszulSign k p • F (normalD P U z))
    (s : S) (w : List A) (q : Q) :
    V.δ (V.primitive U acyclic p F (tensor M s w q)) +
      koszulSign k p • V.primitive U acyclic p F (normalD P U (tensor M s w q)) =
        F (tensor M s w q) := by
  let G := V.primitive U acyclic p F
  have hG := V.primitive_hom U acyclic p F
  generalize he : depth M w = n
  induction n using Nat.strong_induction_on generalizing w s q with
  | h n ih =>
    apply V.fill_right U hF hG
    have lower : (V.δ.comp G + koszulSign k p • G.comp (normalD P U))
         (normalD P U (freeGen M w s)) = F (normalD P U (freeGen M w s)) := by
      apply boundary_ext P U
      intro s' w' q' hw'
      exact ih _ (he ▸ depth_strict M hw') s' w' q' rfl
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      normalD_sq,map_zero,smul_zero,add_zero] at lower
    have hf := hF.2 _ _ (freeGen_grade P s w)
    have hg := hG.2 _ _ (normalD_grade P U (freeGen_grade P s w))
    rw [show degree M.g w+1+(p-1)=degree M.g w+p by omega] at hg
    have grade := (V.weight (degree M.g w+p)).sub_mem hf
      ((V.weight (degree M.g w+p)).smul_mem (koszulSign k p) hg)
    have cyc : V.δ (F (freeGen M w s) - koszulSign k p • G (normalD P U (freeGen M w s))) = 0 := by
      rw [map_sub,map_smul,closed,lower,sub_self]
    rw [primitive_eq,V.split_cycle acyclic _ _ grade cyc,sub_add_cancel]

include acyclic in
theorem kprojective (hF : V.Hom p F) (closed : V.differential U p F = 0) :
    ∃ G : NormalTerm M S Q →ₗ[k] T, V.Hom (p-1) G ∧ V.differential U (p-1) G = F := by
  refine ⟨V.primitive U acyclic p F,V.primitive_hom U acyclic p F,?_⟩
  have cl (z) : V.δ (F z) = koszulSign k p • F (normalD P U z) :=
    sub_eq_zero.mp (LinearMap.congr_fun closed z)
  apply tensor_ext
  intro s w q
  have hs : koszulSign k (p-1) = -koszulSign k p := by
    rw [← neg_neg (koszulSign k (p-1)),neg_sign,sub_add_cancel]
  rw [differential_apply,hs,neg_smul,sub_neg_eq_add]
  exact V.fill_tensor U acyclic p F hF cl s w q

#print axioms primitive_hom
#print axioms fill_tensor
#print axioms kprojective
end Target
end HigherReconstruction.HHBarMap

