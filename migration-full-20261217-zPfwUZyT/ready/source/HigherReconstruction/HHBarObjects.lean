import HigherReconstruction.HHBarKProjective
import HigherReconstruction.HHBarNormalHom

/-!
# §4: actual source and degree-zero targets of normalized Hom

This realizes the normalized module and every degree-zero module as
instances of the dg test data used in the K-projectivity proof. It
compares the literal Hom condition to the normalized Hom submodule.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



open Normal

variable (M) in
noncomputable def normalAction (S Q : Type*) [AddCommGroup S] [Module k S]
    [Ring Q] [Algebra k Q] : RightAct k Q (NormalTerm M S Q) where
  act := {
    toFun := normalAct M
    map_add' q r := by
      apply tensor_ext
      intro s w a
      change tensor M s w (a*(q+r)) = tensor M s w (a*q) + tensor M s w (a*r)
      simp only [tensor,mul_add,TensorProduct.tmul_add,map_add]
    map_smul' c q := by
      apply tensor_ext
      intro s w a
      change tensor M s w (a*(c • q)) = c • tensor M s w (a*q)
      simp only [tensor,mul_smul_comm,TensorProduct.tmul_smul,map_smul]
  }
  one := by
    have h : normalAct (S:=S) M (1:Q) = LinearMap.id := by
      apply tensor_ext
      intro s w q
      rw [tensor_mul,mul_one,LinearMap.id_apply]
    intro z
    exact LinearMap.congr_fun h z
  mul q r := by
    have h : normalAct (S:=S) M (q*r) = (normalAct M r).comp (normalAct M q) := by
      apply tensor_ext
      intro s w a
      rw [tensor_mul,LinearMap.comp_apply,tensor_mul,tensor_mul,mul_assoc]
    intro z
    exact LinearMap.congr_fun h z

theorem normal_act_grade {n : ℤ} {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) (a : A) :
    normalAct M (P.unsuspend (Finsupp.single a 1)) z ∈ normalWeight P S (n+(M.g a+1)) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have h : chainWeight P S n ≤ (chainWeight P S (n+(M.g a+1))).comap
      (mulQ (P.unsuspend (Finsupp.single a 1))) := by
    apply Submodule.span_le.mpr
    rintro y ⟨s,w,b,he,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,mulQ_tmul,
        show n+(M.g a+1)=degree M.g (w++[b])+(M.g a+1)+1 by
          rw [degree_append, show degree M.g [b] = M.g b by simp [degree]]; omega]
    exact weight_product P s w b a
  exact ⟨_,h hx,rfl⟩

noncomputable def normalTarget : Target P (NormalTerm M S Q) where
  action := normalAction M S Q
  δ := normalD P U
  weight := normalWeight P S
  square := normalD_sq P U
  δ_grade _ _ h := normalD_grade P U h
  act_grade _ _ h a := normal_act_grade P h a
  leibniz _ _ h q := normalD_act P U h q

variable (W : RightAct k R T)

noncomputable def concentrated : Target P T where
  action := {
    act := W.act.comp P.π.toLinearMap
    one x := by change W.act (P.π 1) x = x; rw [map_one,W.one]
    mul q r x := by
      change W.act (P.π (q*r)) x = W.act (P.π r) (W.act (P.π q) x)
      rw [map_mul,W.mul]
  }
  δ := 0
  weight i := if i=0 then ⊤ else ⊥
  square _ := rfl
  δ_grade _ _ _ := Submodule.zero_mem _
  act_grade i x hx a := by
    change W.act (P.π (P.unsuspend (Finsupp.single a 1))) x ∈ _
    by_cases hi : i=0
    · subst i
      by_cases ha : M.g a = -1
      · simp [ha]
      · simp [P.proj,M.projGrade a ha]
    · have h : x = 0 := by simpa [hi] using hx
      simp [h]
  leibniz i x _ q := by
    change (0:T) = W.act (P.π q) 0 + koszulSign k i • W.act (P.π (P.dQ q)) x
    simp [P.π_dQ]

theorem concentrated_hom (p : ℤ) (F : NormalTerm M S Q →ₗ[k] T) :
    (concentrated P W).Hom p F ↔ F ∈ normalCochains P W S p := by
  constructor
  · rintro ⟨right,grade⟩
    refine ⟨right,?_⟩
    intro i hi z hz
    have e := grade i z hz
    change F z ∈ (if i+p=0 then (⊤:Submodule k T) else ⊥) at e
    simpa only [if_neg (show i+p ≠ 0 by omega),Submodule.mem_bot] using e
  · intro h
    refine ⟨h.1,?_⟩
    intro i z hz
    change F z ∈ (if i+p=0 then (⊤:Submodule k T) else ⊥)
    by_cases e : i+p=0
    · simp [e]
    · rw [if_neg e,Submodule.mem_bot]
      exact h.2 i (by omega) z hz

theorem normalAug_hom : (concentrated P U).Hom 0 (normalAug P U) := by
  apply (concentrated_hom P U _ _).mpr
  refine ⟨normalAug_act P U,?_⟩
  intro i hi z hz
  exact normalAug_grade P U (by omega) hz

theorem concentrated_differential (p : ℤ) (F : normalCochains P W S p) :
    (concentrated P W).differential U p F.val = (normalHomD P U W p F).val := by
  apply LinearMap.ext
  intro z
  rw [Target.differential_apply,normalHomD_formula,LinearMap.smul_apply,LinearMap.comp_apply]
  change (0:T) - koszulSign k p • _ = _
  rw [zero_sub,← neg_sign,neg_smul]

#print axioms concentrated_differential
#print axioms normalTarget
#print axioms concentrated_hom
#print axioms normalAug_hom
end HigherReconstruction.HHBarMap

