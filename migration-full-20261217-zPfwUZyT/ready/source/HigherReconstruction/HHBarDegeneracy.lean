import HigherReconstruction.HHBarChainSquare

/-!
# §4: unit degeneracies form a dg submodule

Normalization is the quotient by tensors whose *middle word* contains the
strict unit. Neither the empty word nor a terminal right factor 1 is removed.
In particular the unit's two adjacent binary insertions cancel one another
in the interior and cancel the appropriate endpoint at the boundary.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



def degenerate (M : Model k A R) (S Q : Type*) [AddCommGroup S] [Module k S]
    [Ring Q] [Algebra k Q] : Submodule k (FreeTerm k A S Q) :=
  Submodule.span k {z | ∃ (s : S) (w : List A) (q : Q), M.u ∈ w ∧
      z = (s ⊗ₜ[k] word w) ⊗ₜ[k] q}

abbrev NormalTerm (M : Model k A R) (S Q : Type*) [AddCommGroup S] [Module k S]
    [Ring Q] [Algebra k Q] := FreeTerm k A S Q ⧸ degenerate M S Q

theorem degenerate_le_ker (M : Model k A R) (F : OnFree k A S T Q) :
    degenerate M S Q ≤ LinearMap.ker F ↔
    ∀ (s : S) (w : List A) (q : Q), M.u ∈ w → F ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = 0 := by
  rw [degenerate,Submodule.span_le]
  constructor
  · intro h s w q hw
    exact h ⟨s,w,q,hw,rfl⟩
  · rintro h z ⟨s,w,q,hw,rfl⟩
    exact h s w q hw

theorem degenerate_mkQ (M : Model k A R) (s : S) (w : List A) (q : Q) (hw : M.u ∈ w) :
    (degenerate M S Q).mkQ ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨s,w,q,hw,rfl⟩

theorem norm_D {F : OnFree k A S T Q}
    (norm : ∀ (s : S) (w : List A) (q : Q), M.u ∈ w → F ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = 0)
    (s : S) (w : List A) (q : Q) (hw : M.u ∈ w) :
    F (chainD P U ((s ⊗ₜ[k] word w) ⊗ₜ[k] q)) = 0 := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hw
  have internal := source_unit M (φ:=F.comp (middle s q)) (fun z hz => norm s z q hz) l r
  simp only [LinearMap.comp_apply,middle_apply] at internal
  have leftEnd : F
      (match l++M.u::r with
      | [] => 0
      | a :: t => ((U.act (M.proj (Finsupp.single a 1)) s) ⊗ₜ[k] word t) ⊗ₜ[k] q) =
      if l.isEmpty then F ((s ⊗ₜ[k] word (l++r)) ⊗ₜ[k] q) else 0 := by
    cases l with
    | nil => simp [M.projUnit,U.one]
    | cons a t =>
      simp only [List.cons_append,List.isEmpty_cons,Bool.false_eq_true,if_false]
      exact norm _ _ _ (by simp)
  have rightEnd : F
      (match (l++M.u::r).reverse with
      | [] => 0
      | a :: t => koszulSign k (degree M.g t.reverse) •
        ((s ⊗ₜ[k] word t.reverse) ⊗ₜ[k] (P.unsuspend (Finsupp.single a 1) * q))) =
      if r.isEmpty then koszulSign k (degree M.g l) •
        F ((s ⊗ₜ[k] word (l++r)) ⊗ₜ[k] q) else 0 := by
    cases r using List.reverseRecOn with
    | nil => simp [P.one]
    | append_singleton t a =>
      have e : l++M.u::(t++[a]) = (l++M.u::t)++[a] := by simp
      rw [e,List.reverse_concat]
      simp only [List.reverse_reverse,map_smul]
      rw [norm _ _ _ (by simp)]
      simp
  rw [chainD_word]
  unfold basisBoundary
  rw [map_add,map_sub,map_add,internal,map_smul,norm _ _ _ hw,
      smul_zero,add_zero]
  refine Eq.trans (congrArg₂ (·-·) (congrArg₂ (·+·) rfl leftEnd) rightEnd) ?_
  cases l <;> cases r <;> simp [degree,koszulSign]

theorem norm_h {F : OnFree k A S T Q}
    (norm : ∀ (s : S) (w : List A) (q : Q), M.u ∈ w → F ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = 0)
    (s : S) (w : List A) (q : Q) (hw : M.u ∈ w) :
    F (extraDegeneracy P ((s ⊗ₜ[k] word w) ⊗ₜ[k] q)) = 0 := by
  rw [h_word,map_smul]
  have h : F ((s ⊗ₜ[k] (word w * letter (P.unsuspend.symm q))) ⊗ₜ[k] (1:Q)) = 0 := by
    apply linear_kill (F.comp (middle s (1:Q))) (P:=fun z => M.u ∈ z)
      (fun z hz => norm s z 1 hz)
    exact supported_mul (supported_word hw) (supported_any _)
      (fun _ _ h _ => List.mem_append_left _ h)
  rw [h,smul_zero]

theorem degenerate_D : degenerate M S Q ≤ (degenerate M S Q).comap (chainD P U) := by
  apply Submodule.span_le.mpr
  rintro z ⟨s,w,q,hw,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,← Submodule.Quotient.mk_eq_zero]
  exact norm_D P U (degenerate_mkQ M) s w q hw

theorem degenerate_h : degenerate M S Q ≤ (degenerate M S Q).comap (extraDegeneracy P) := by
  apply Submodule.span_le.mpr
  rintro z ⟨s,w,q,hw,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,← Submodule.Quotient.mk_eq_zero]
  exact norm_h P (degenerate_mkQ M) s w q hw

theorem degenerate_mul (M : Model k A R) (q : Q) :
    degenerate M S Q ≤ (degenerate M S Q).comap (mulQ q) := by
  apply Submodule.span_le.mpr
  rintro z ⟨s,w,r,hw,rfl⟩
  exact Submodule.subset_span ⟨s,w,r*q,hw,rfl⟩

theorem degenerate_augment : degenerate M S Q ≤ LinearMap.ker (augment P U) := by
  apply (degenerate_le_ker M _).mpr
  intro s w q hw
  cases w <;> simp_all only [List.not_mem_nil,augment_word,List.isEmpty_cons,
     Bool.false_eq_true,if_false]

#print axioms degenerate_D
#print axioms degenerate_h
#print axioms degenerate_augment
end HigherReconstruction.HHBarMap

