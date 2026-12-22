import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeFactorInjective31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31

/-! Exact reflection and real-axis equalities in the whole retained
factor of the canonical labelled ARRTW closure. These are closed
equations of the original doubled labels, not extra chart hypotheses. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWWholeTuple31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (i : CFDoubleLabels31 b n) : ℝ × ℝ :=
  (w (cf31ARRTWWholeRetained31 b n)).val ⟨i,Finset.mem_univ _⟩

theorem cf31ARRTWWholeTuple_continuous31 (i : CFDoubleLabels31 b n) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 b n => cf31ARRTWWholeTuple31 w i) := by
  let S := cf31ARRTWWholeRetained31 b n
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥S.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  exact (continuous_apply ⟨i,Finset.mem_univ _⟩).comp
    (hval.comp (continuous_apply S))

theorem cf31ARRTWWholeTuple_reflected31
    {w : CF31ARRTWEllipsoidProduct31 b n} (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i : Fin (b+1)) :
    cf31ARRTWWholeTuple31 w (.inr (.inl i)) =
      bar (cf31ARRTWWholeTuple31 w (.inl i)) := by
  let A : Set (CF31ARRTWEllipsoidProduct31 b n) :=
    {w | cf31ARRTWWholeTuple31 w (.inr (.inl i)) = bar (cf31ARRTWWholeTuple31 w (.inl i))}
  have hp := cf31ARRTWWholeTuple_continuous31 (b:=b) (n:=n) (.inl i)
  have hbar : Continuous
      (fun w : CF31ARRTWEllipsoidProduct31 b n => bar (cf31ARRTWWholeTuple31 w (.inl i))) :=
    hp.fst.prodMk hp.snd.neg
  have hA : IsClosed A := isClosed_eq (cf31ARRTWWholeTuple_continuous31 (.inr (.inl i))) hbar
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ A := by
    rintro _ ⟨U,rfl⟩
    change cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U) (.inr (.inl i)) =
      bar (cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U) (.inl i))
    unfold cf31ARRTWWholeTuple31
    rw [cf31ARRTWOpenEllipsoid_wholeRead31 U (.inr (.inl i)),
      cf31ARRTWOpenEllipsoid_wholeRead31 U (.inl i)]
    rfl
  exact closure_minimal hinc hA hw

theorem cf31ARRTWWholeTuple_ground31
    {w : CF31ARRTWEllipsoidProduct31 b n} (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i : Fin n) :
    (cf31ARRTWWholeTuple31 w (.inr (.inr i))).2 = 0 := by
  let A : Set (CF31ARRTWEllipsoidProduct31 b n) :=
    {w | (cf31ARRTWWholeTuple31 w (.inr (.inr i))).2 = 0}
  have hA : IsClosed A :=
    isClosed_eq (cf31ARRTWWholeTuple_continuous31 (.inr (.inr i))).snd continuous_const
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ A := by
    rintro _ ⟨U,rfl⟩
    change (cf31ARRTWWholeTuple31 (cf31ARRTWOpenEllipsoid31 U) (.inr (.inr i))).2 = 0
    unfold cf31ARRTWWholeTuple31
    rw [cf31ARRTWOpenEllipsoid_wholeRead31 U (.inr (.inr i))]
  exact closure_minimal hinc hA hw

#print axioms cf31ARRTWWholeTuple_continuous31
#print axioms cf31ARRTWWholeTuple_reflected31
#print axioms cf31ARRTWWholeTuple_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
