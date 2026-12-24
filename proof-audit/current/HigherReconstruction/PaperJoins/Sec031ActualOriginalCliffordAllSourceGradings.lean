import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorFromActualMixedAndCliffordCuts
import HigherReconstruction.HHAngularCFApplication

/-! Actual odd first-row grading is a theorem of the named PBW formula, not a
user-supplied input. In fact the same integer degree calculation covers all
physical arities and all integral ground exponents, without imposing A5. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators

section Generic
variable {k S : Type} [Field k]

private def outputAtGrade31 (g : S → ℤ) (d : ℤ) : Submodule k (S →₀ k) where
  carrier := {c | ∀ a, g a ≠ d → c a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy a ha
    simp only [Finsupp.add_apply,hx a ha,hy a ha,add_zero]
  smul_mem' := by
    intro r x hx a ha
    simp only [Finsupp.smul_apply,hx a ha,smul_zero]

private theorem each_sample_has_odd_grade31 (g : S → ℤ) {p : ℤ}
    {f : List (S × ℤ) → (S × ℤ →₀ k)} (hf : HigherReconstruction.Characteristic.ArrayGraded (wt false g) p f)
    (w u : List (S × ℤ)) (hu : u.map Prod.fst = w.map Prod.fst) :
    (Finsupp.lmapDomain k k (fun q : S × ℤ =>
      (q.1,2*q.2+(w.map Prod.snd).sum-2*(u.map Prod.snd).sum))) (f u) ∈
        outputAtGrade31 (wt true g) (degree (wt true g) w + p) := by
  classical
  intro a ha
  by_contra hn
  have hm : a ∈ (Finsupp.mapDomain (fun q : S × ℤ =>
      (q.1,2*q.2+(w.map Prod.snd).sum-2*(u.map Prod.snd).sum)) (f u)).support :=
    Finsupp.mem_support_iff.mpr hn
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
  apply ha
  have e := hf u b hb
  have eo : origin g u = origin g w := congrArg (degree g) hu
  rw [degree_wt] at e ⊢
  simp only [wt,charge,step,one_mul,eo] at e ⊢
  omega

private theorem even_word_ground_charge31 (w : List (S × ℤ))
    (he : ∀ a ∈ w, a.2 % 2 = 0) :
    (w.map Prod.snd).sum = 2*((w.map (fun a => a.2 / 2)).sum) := by
  induction w with
  | nil => simp
  | cons a l ih =>
    have ha := he a (by simp)
    have hl := ih (fun b hb => he b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons]
    omega

end Generic

universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

/-- For the ORIGINAL interpolated odd operator (all source rows), in its
ordinary representation before the named involution `Unsuspend.move`. -/
theorem original_physical_odd_all_graded31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (js : List (Weight.Key I)) :
    HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) (Grid.index js) (physicalOddCF31 A o P js) := by
  classical
  let U := Unsuspend.component A o P js
  have evenG : HigherReconstruction.Characteristic.ArrayGraded (wt false P.g) (Grid.index js) U := by
    dsimp only [U]
    rw [← Unsuspend.undo_taylor A o P]
    exact Unsuspend.shunt_graded (Unsuspend.susp P) (Grid.index js) _
      (Unsuspend.taylor_typed A o P js)
  intro w a ha
  let M := outputAtGrade31 (k:=k) (wt true P.g) (degree (wt true P.g) w + Grid.index js)
  have mem : physicalOddCF31 A o P js w ∈ M := by
    unfold physicalOddCF31
    dsimp only
    split
    next he =>
      let v := w.map (fun a : E P => (a.1,a.2/2))
      have coords : v.map Prod.fst = w.map Prod.fst := by
        simp only [v,List.map_map,Function.comp_def]
      have charge0 : (w.map Prod.snd).sum=2*(v.map Prod.snd).sum := by
        simpa only [v,List.map_map,Function.comp_def] using even_word_ground_charge31 w he
      have h := each_sample_has_odd_grade31 P.g evenG w v coords
      have funEq : (fun q : E P => (q.1,2*q.2+(w.map Prod.snd).sum-2*(v.map Prod.snd).sum)) =
        (fun q : E P => (q.1,2*q.2)) := by
        funext q; congr 1; omega
      rw [funEq] at h
      exact h
    next _ =>
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro π _
      apply Submodule.smul_mem
      let t (b : Fin w.length) : ℤ := (w.get b).2/2 + ((π b).val:ℤ)
      let v := List.ofFn fun b : Fin w.length => ((w.get b).1,t b)
      have coords : v.map Prod.fst = w.map Prod.fst := by
        rw [show w.map Prod.fst = List.ofFn (fun b : Fin w.length => (w.get b).1) by
          rw [List.ofFn_comp' w.get Prod.fst,List.ofFn_get]]
        simp only [v,List.map_ofFn,Function.comp_def]
      have hs : (v.map Prod.snd).sum = ∑ b : Fin w.length,t b := by
        simp only [v,List.map_ofFn,Function.comp_def,List.sum_ofFn]
      have h := each_sample_has_odd_grade31 P.g evenG w v coords
      rw [hs] at h
      exact h
  by_contra ne
  exact (Finsupp.mem_support_iff.mp ha) (mem a ne)

#print axioms original_physical_odd_all_graded31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
