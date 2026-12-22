import HigherReconstruction.HHBarGrading

/-!
# §4: direct homogeneous decomposition after quotienting by the unit

For a word w the projection to total degree i selects degree i−|w| in
the unshifted final factor. This projection respects the actual unit
quotient. No complement of degenerate words is needed.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable (P)

namespace Normal

noncomputable def rawProj (i : ℤ) : FreeTerm k A S Q →ₗ[k] FreeTerm k A S Q :=
  gen (fun w => (tri (S:=S) (Q:=Q) (word w)).compl₂ (P.project (i-degree M.g w)))

theorem rawProj_tensor (i : ℤ) (s : S) (w : List A) (q : Q) :
    rawProj P i ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) =
      (s ⊗ₜ[k] word w) ⊗ₜ[k] P.project (i-degree M.g w) q := by
  rw [rawProj,gen_word]
  rfl

noncomputable def project (i : ℤ) : NormalTerm M S Q →ₗ[k] NormalTerm M S Q :=
  (degenerate M S Q).mapQ _ (rawProj P i) (by
    apply Submodule.span_le.mpr
    rintro z ⟨s,w,q,hw,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,rawProj_tensor]
    exact Submodule.subset_span ⟨s,w,_,hw,rfl⟩)

theorem proj_tensor (i : ℤ) (s : S) (w : List A) (q : Q) :
    project P i (tensor M s w q) = tensor M s w (P.project (i-degree M.g w) q) :=
  congrArg (degenerate M S Q).mkQ (rawProj_tensor P i s w q)

theorem proj_hit (i : ℤ) (x : NormalTerm M S Q) (hx : x ∈ normalWeight P S i) :
    project P i x = x := by
  obtain ⟨y,hy,rfl⟩ := hx
  have h : chainWeight P S i ≤ LinearMap.ker
      ((project P i - LinearMap.id).comp (degenerate M S Q).mkQ) := by
    apply Submodule.span_le.mpr
    rintro z ⟨s,w,a,ha,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.sub_apply,
        LinearMap.id_apply,sub_eq_zero]
    change project P i (tensor M s w (P.unsuspend (Finsupp.single a 1))) = _
    rw [proj_tensor,P.project_atom,if_pos (by omega)]
    rfl
  exact sub_eq_zero.mp (show project P i _ - (degenerate M S Q).mkQ y = 0 from h hy)

theorem proj_miss (i j : ℤ) (ne : j ≠ i) (x : NormalTerm M S Q)
    (hx : x ∈ normalWeight P S j) : project P i x = 0 := by
  obtain ⟨y,hy,rfl⟩ := hx
  have h : chainWeight P S j ≤ LinearMap.ker
      ((project P i).comp (degenerate M S Q).mkQ) := by
    apply Submodule.span_le.mpr
    rintro z ⟨s,w,a,ha,rfl⟩
    change project P i (tensor M s w (P.unsuspend (Finsupp.single a 1))) = 0
    rw [proj_tensor,P.project_atom,if_neg (by omega)]
    simp [tensor]
  exact h hy

theorem internal (S : Type u) [AddCommGroup S] [Module k S] :
    DirectSum.IsInternal (normalWeight P S) :=
  internal_of_weight_projection _ (project P) (normal_spans P S) (proj_hit P) (proj_miss P)

theorem nonpositive (S : Type u) [AddCommGroup S] [Module k S] {i : ℤ} (hi : 0 < i) :
    normalWeight P S i = ⊥ := by
  have h : chainWeight P S i = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro z ⟨s,w,a,ha,_⟩
    have he := tensor_span M w
    have hb := M.nonpos a
    omega
  rw [normalWeight,h,Submodule.map_bot]

end Normal

namespace Target
variable {P} (V : Target P T)

/-- The action on arbitrary homogeneous Q-elements, not just the chosen basis. -/
theorem act_weight {i j : ℤ} {x : T} {q : Q} (hx : x ∈ V.weight i) (hq : q ∈ P.weight j) :
    V.action.act q x ∈ V.weight (i+j) := by
  have e : P.weight j ≤ (V.weight (i+j)).comap (V.action.act.flip x) := by
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha,rfl⟩
    rw [← ha]
    exact V.act_grade i x hx a
  exact e hq

end Target

theorem normal_act_weight {i j : ℤ} {z : NormalTerm M S Q} {q : Q}
    (hz : z ∈ normalWeight P S i) (hq : q ∈ P.weight j) :
    normalAct M q z ∈ normalWeight P S (i+j) := by
  have h : P.weight j ≤ (normalWeight P S (i+j)).comap ((normalAction M S Q).act.flip z) := by
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha,rfl⟩
    rw [← ha]
    exact normal_act_grade P hz a
  exact h hq

#print axioms Normal.internal
#print axioms Normal.nonpositive
#print axioms normal_act_weight
end HigherReconstruction.HHBarMap

