import HigherReconstruction.HHCellTail

/-!
# The acyclic quotient above the cutoff

No abstract t-structure or orthogonality theorem. The projection to
this quotient will itself be null-homotopic by K-projectivity.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

variable (V : Target P X) (j : ℤ)
abbrev Cut := X ⧸ small V j

def project : X →ₗ[k] Cut V j := (small V j).mkQ

theorem rep : Function.Surjective (project V j) := Submodule.mkQ_surjective _

theorem proj_zero (x : X) : project V j x = 0 ↔ x ∈ small V j :=
  Submodule.Quotient.mk_eq_zero _

def cutAct : RightAct k Q (Cut V j) where
  act := {
    toFun q := (small V j).mapQ (small V j) (V.action.act q) (small_act V j q)
    map_add' q r := by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := rep V j z
      change project V j (V.action.act (q+r) x) =
        project V j (V.action.act q x) + project V j (V.action.act r x)
      rw [map_add, LinearMap.add_apply, map_add]
    map_smul' c q := by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := rep V j z
      change project V j (V.action.act (c • q) x) = c • project V j (V.action.act q x)
      rw [map_smul,LinearMap.smul_apply,map_smul]
  }
  one z := by
    obtain ⟨x,rfl⟩ := rep V j z
    exact congrArg (project V j) (V.action.one x)
  mul a b z := by
    obtain ⟨x,rfl⟩ := rep V j z
    exact congrArg (project V j) (V.action.mul a b x)

def cut : Target P (Cut V j) where
  action := cutAct V j
  δ := (small V j).mapQ (small V j) V.δ (small_d V j)
  weight i := (V.weight i).map (project V j)
  square z := by
    obtain ⟨x,rfl⟩ := rep V j z
    exact (congrArg (project V j) (V.square x)).trans (map_zero _)
  δ_grade := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨V.δ x,V.δ_grade i x hx,rfl⟩
  act_grade := by
    rintro i _ ⟨x,hx,rfl⟩ a
    exact ⟨_,V.act_grade i x hx a,rfl⟩
  leibniz := by
    rintro i _ ⟨x,hx,rfl⟩ q
    change project V j (V.δ (V.action.act q x)) =
      project V j (V.action.act q (V.δ x)) +
        koszulSign k i • project V j (V.action.act (P.dQ q) x)
    rw [V.leibniz i x hx,map_add,map_smul]

theorem cut_acyclic (sep : Separated V) (ex : ExactFrom V j) : (cut V j).Acyclic := by
  rintro i _ ⟨x,hx,rfl⟩ h
  by_cases hi : i < j
  · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans ((proj_zero V j x).mpr
      (small_in V j hi hx)).symm⟩
  · have dx : V.δ x = 0 := small_disjoint V j sep (i:=i+1) (by omega)
      (V.δ_grade i x hx) ((proj_zero V j _).mp h)
    obtain ⟨y,hy,e⟩ := ex i (le_of_not_gt hi) x hx dx
    exact ⟨project V j y,⟨y,hy,rfl⟩,congrArg (project V j) e⟩

theorem project_hom : V.GrMap (cut V j) 0 (project V j) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro i x hx
  rw [add_zero]
  exact ⟨x,hx,rfl⟩

theorem cut_null (sep : Separated V) (ex : ExactFrom V j)
    (kp : V.KProjective) :
    ∃ g : X →ₗ[k] Cut V j, V.GrMap (cut V j) (-1) g ∧
      ∀ x, (cut V j).δ (g x) + g (V.δ x) = project V j x := by
  obtain ⟨g,hg,e⟩ := kp _ (cut V j) (cut_acyclic V j sep ex) 0
    (project V j) (project_hom V j) (fun _ => by rw [sign_zero,one_smul]; rfl)
  refine ⟨g,hg,?_⟩
  intro x
  have en := e x
  have h : koszulSign k (0-1) = -1 := by
    rw [show (0:ℤ)-1 = 1+2*(-1) by omega,sign_even,sign_one]
  rw [h, neg_one_smul, sub_neg_eq_add] at en
  exact en

end
end HigherReconstruction.HHCells
