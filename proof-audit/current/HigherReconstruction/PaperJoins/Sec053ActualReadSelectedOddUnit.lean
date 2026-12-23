import HigherReconstruction.IWWindow

set_option autoImplicit false
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian

universe u
variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
variable {W : HAdjoin.Data k Λ} {Z : HAdjoin.Data k Γ}
    [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
    {P : Pack k W.words.fragment.H0} {Q : Pack k Z.words.fragment.H0}
    (p : Represents W P) (q : Represents Z Q)
    (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

set_option maxHeartbeats 1800000 in
/-- Read the actual odd map and normalized binary correction at the same even label.
The independent geometric premise is the two lines' comparison at this φ, not
a comparison of the two geometric ground rings or a lift of a stable-centre unit. -/
theorem chosenWindowOddUnit53
    (s : (balanced W).Choice) (r : (balanced Z).Choice)
    (h : (P.chart.intrinsic Q.chart φ).change.transportEquiv '' p.line = q.line) :
    let c := (P.chart.intrinsic Q.chart φ).change
    let x := p.coefficient s
    let y := q.coefficient r
    ∃ u : (Subring.center Q.R)ˣ, ∃ f : FixedPhi.FirstIso (minimal x s) (minimal y r),
      f.h0 = φ ∧
      (∀ n : Omega k P.R, f.unary.e n = (u : Subring.center Q.R) • c.coeff.e n) ∧
      windowBoth W Z φ
        (fun m => y.e.symm ((u : Subring.center Q.R) • c.coeff.e (x.e m))) := by
  let c := (P.chart.intrinsic Q.chart φ).change
  let x := p.coefficient s
  let y := q.coefficient r
  have w : windowOver W Z φ := (p.first q φ).mpr h
  obtain ⟨f,hf⟩ := (Labelled.direct_first x y φ).mp ((window_path_iff W Z φ).mp w)
  rcases f with ⟨g,e,he,n,hn,en⟩
  change g = φ at hf
  subst g
  letI : Finite (MaximalSpectrum (Subring.center Q.R)) := SemiLocal.dual (O k) Q.chart.dualFrame
  obtain ⟨u,hu⟩ := Q.chart.dualFrame.endScalars.ratio_unit e c.coeff he c.kcomm
  let f : FixedPhi.FirstIso (minimal x s) (minimal y r) := ⟨φ,e,he,n,hn,en⟩
  exact ⟨u,f,rfl,hu,(window_fixed W Z φ x y _).mpr
    ⟨f,rfl,fun m => congrArg (fun v => y.e.symm v) (hu (x.e m))⟩⟩

#print axioms chosenWindowOddUnit53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents
end
