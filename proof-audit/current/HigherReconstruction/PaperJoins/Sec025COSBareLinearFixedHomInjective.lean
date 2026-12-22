import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient
import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo

/-! At *fixed* endpoints the true bare reading has a literal linear left
inverse. This does not assert that the different vertex identities have
different images in the raw algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {J : ℤ → Type}

private def undoGenerators21 (k : Type) [Field k] (e : A ≃ Sigma J) :
    RawBlockAlgebra21 k J →ₐ[k] Words k (List A) :=
  FreeAlgebra.lift k (fun b : NonemptyBlock21 J => word [b.val.map e.symm])

private theorem undoGenerator21 (e : A ≃ Sigma J) (b : NonemptyBlock21 J) :
    undoGenerators21 k e (bareBlock21 k b) = word [b.val.map e.symm] :=
  FreeAlgebra.lift_ι_apply (R:=k) _ b

private theorem undoProduct21 (e : A ≃ Sigma J) (p : List (List A))
    (nz : ∀ b ∈ p, b ≠ []) :
    undoGenerators21 k e ((p.map (fun b => bareCobOneBlock21 k (b.map e))).prod) =
      word p := by
  induction p with
  | nil => exact map_one _
  | cons b p ih =>
    have hb : b ≠ [] := nz b (by simp)
    have hn : b.map e ≠ [] := by simpa using hb
    have rep : bareCobOneBlock21 k (b.map e) = bareBlock21 k ⟨b.map e,hn⟩ := by
      simp [bareCobOneBlock21,hn]
    have back (w : List A) : (w.map e).map e.symm = w := by
      induction w with
      | nil => rfl
      | cons a w h => simp only [List.map_cons,Equiv.symm_apply_apply,h]
    have rb : undoGenerators21 k e (bareCobOneBlock21 k (b.map e)) = word [b] := by
      rw [rep,undoGenerator21]
      change (word [((b.map e).map e.symm)] : Words k (List A)) = word [b]
      rw [back]
    have tail := ih (fun z hz => nz z (List.mem_cons_of_mem _ hz))
    change undoGenerators21 k e (bareCobOneBlock21 k (b.map e) *
      (p.map (fun z => bareCobOneBlock21 k (z.map e))).prod) = word (b::p)
    rw [map_mul,rb,tail,← word_append]
    rfl

/-- Recovering the entire ordered list, not only total degree or length. -/
theorem bareRead_recovers_original_words21 (e : A ≃ Sigma J) {i l : O}
    (P : Macro H i l) :
    (FreeAlgebra.lift k (fun b : NonemptyBlock21 J => (word [b.val.map e.symm] : Words k (List A))))
      (bareRead k e P) = word P.val :=
  undoProduct21 e P.val P.property.1

private def pickMacro21 (k : Type) [Field k] (H : Incidence A O) (i l : O)
    (w : FreeMonoid (List A)) : Macro H i l →₀ k :=
  if h : (∀ b ∈ FreeMonoid.toList w, b ≠ []) ∧ H.Path i l (FreeMonoid.toList w).flatten
    then Finsupp.single ⟨FreeMonoid.toList w,h⟩ 1 else 0

private def recoverHom21 (k : Type) [Field k] (H : Incidence A O) (i l : O) :
    Words k (List A) →ₗ[k] (Macro H i l →₀ k) :=
  Finsupp.linearCombination k (pickMacro21 k H i l)

private theorem recoverHom_word21 {i l : O} (P : Macro H i l) :
    recoverHom21 k H i l (word P.val) = Finsupp.single P 1 := by
  change (Finsupp.linearCombination k (pickMacro21 k H i l))
    (Finsupp.single (FreeMonoid.ofList P.val) 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
  change (if h : (∀ b ∈ P.val, b ≠ []) ∧ H.Path i l P.val.flatten
    then Finsupp.single (⟨P.val,h⟩ : Macro H i l) (1:k) else 0) = _
  rw [dif_pos P.property]

theorem bareLinear_injective_at_fixed_Hom21 (e : A ≃ Sigma J) (i l : O) :
    Function.Injective (bareLinear (H:=H) k e i l) := by
  let F := bareLinear (H:=H) k e i l
  let K := (recoverHom21 k H i l).comp (undoGenerators21 k e).toLinearMap
  have left (x : Macro H i l →₀ k) : K (F x) = x := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f h hf hh => simp only [map_add,hf,hh]
    | single p c =>
      have image : F (Finsupp.single p c) = c • bareRead k e p :=
        Finsupp.linearCombination_single (v:=fun p : Macro H i l => bareRead k e p) k c p
      rw [image,map_smul]
      change c • recoverHom21 k H i l (undoGenerators21 k e (bareRead k e p)) = Finsupp.single p c
      have rp : undoGenerators21 k e (bareRead k e p) = word p.val :=
        undoProduct21 e p.val p.property.1
      rw [rp,recoverHom_word21,Finsupp.smul_single']
      change Finsupp.single p (c*1) = Finsupp.single p c
      rw [mul_one]
  intro x y h
  exact (left x).symm.trans ((congrArg K h).trans (left y))

#print axioms bareRead_recovers_original_words21
#print axioms bareLinear_injective_at_fixed_Hom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end