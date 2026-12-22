import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient

/-! The true contextual local-unit relations are homogeneous for the
integer degree, even over fields where a parity sign cannot separate
degrees. No identification between the different vertex identities. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

def macroIntDegree21 (g : A → ℤ) {i t : O} (X : Macro H i t) : ℤ :=
  degree (fun w : List A => degree g w+1) X.val

theorem macroIntDegree_paste21 {i j t : O} (P : Macro H i j) (T : Macro H j t) :
    macroIntDegree21 g (paste P T) = macroIntDegree21 g P + macroIntDegree21 g T := by
  change degree (fun w : List A => degree g w+1) (P.val++T.val) =
    degree (fun w : List A => degree g w+1) P.val + degree (fun w : List A => degree g w+1) T.val
  rw [degree_append]

theorem macroIntDegree_eta21 (W : Objectwise H g u m) (j : O) :
    macroIntDegree21 g (eta W j)=0 := by
  change ((g (u j)+0)+1)+0=0
  have h:=W.unit_degree j
  omega

def macroIntProject21 (k : Type) [Field k] (g : A → ℤ) (i t : O) (n : ℤ) :
    (Macro H i t →₀ k) →ₗ[k] (Macro H i t →₀ k) :=
  Finsupp.linearCombination k (fun X : Macro H i t =>
    if macroIntDegree21 g X=n then Finsupp.single X 1 else 0)

private theorem projectAtom21 {i t : O} (n : ℤ) (X : Macro H i t) :
    macroIntProject21 k g i t n (Finsupp.single X 1) =
      if macroIntDegree21 g X=n then Finsupp.single X 1 else 0 := by
  rw [macroIntProject21,Finsupp.linearCombination_single,one_smul]

theorem actual_integer_projection_preserves_unitSpan21 (W : Objectwise H g u m)
    (i t : O) (n : ℤ) :
    unitSpan W i t ≤ (unitSpan W i t).comap (macroIntProject21 k g i t n) := by
  let K:=unitSpan W i t
  apply Submodule.span_le.mpr
  intro x hx
  change Rel W i t x at hx
  change macroIntProject21 k g i t n x ∈ K
  cases hx with
  | unit j P T =>
    have gd : macroIntDegree21 g (paste (paste P (eta W j)) T)=
        macroIntDegree21 g (paste P T) := by
      simp only [macroIntDegree_paste21,macroIntDegree_eta21,add_zero]
    rw [map_sub,projectAtom21,projectAtom21,gd]
    by_cases hh : macroIntDegree21 g (paste P T)=n
    · simp only [if_pos hh]
      exact Submodule.subset_span (Rel.unit (W:=W) j P T)
    · simp only [if_neg hh,sub_self]
      exact K.zero_mem
  | marked j s P T w hp ne big v hit =>
    rw [projectAtom21]
    by_cases hh : macroIntDegree21 g (paste (paste P (block w hp ne)) T)=n
    · simp only [if_pos hh]
      exact Submodule.subset_span (Rel.marked (W:=W) j s P T w hp ne big v hit)
    · simp only [if_neg hh]
      exact K.zero_mem

/-- The true integer-by-integer projector, already defined on the SAME
original quotient. No graded injectivity of that quotient is assumed. -/
theorem actual_integer_projection_on_original_quotient21 (W : Objectwise H g u m)
    (i t : O) (n : ℤ) :
    let K:=unitSpan W i t
    let E:=Macro H i t →₀ k
    ∃! p : (E⧸K) →ₗ[k] (E⧸K), ∀ x : E,
      p (K.mkQ x)=K.mkQ (macroIntProject21 k g i t n x) := by
  let K:=unitSpan W i t
  let F:=macroIntProject21 (H:=H) k g i t n
  have h : K≤LinearMap.ker (K.mkQ.comp F) := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero K).mpr (actual_integer_projection_preserves_unitSpan21 W i t n hx)
  refine ⟨K.liftQ (K.mkQ.comp F) h,?_,?_⟩
  · intro x; rfl
  · intro p hp
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩:=K.mkQ_surjective x
    exact hp y

#print axioms macroIntDegree_eta21
#print axioms actual_integer_projection_preserves_unitSpan21
#print axioms actual_integer_projection_on_original_quotient21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
