import HigherReconstruction.DiagonalNormalFilteredFirst
import HigherReconstruction.HHAngularAxisLaurent

/-! Wrong shifted degree forces an actual even first Taylor coefficient
to be zero, for every choice of integral input exponents on the same
ordered exterior word. The common period cancels in the original grade. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (B : Palette k I)

theorem printedCFFirstActualWrongEvenGrade31 (z : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (a : Fin n → B.S) (e : Fin n → ℤ)
    (b : B.S) (t : ℤ)
    (hn : B.g b + 2*t ≠ degree B.g (List.ofFn a) + (d-1)) :
    actualFirst B z W (d-1) x.val (List.ofFn (fun i => (a i,e i)))
      (b,t+degreeSum Finset.univ e) = 0 := by
  classical
  let w : List (B.S × ℤ) := List.ofFn (fun i => (a i,e i))
  let j : B.S × ℤ := (b,t+degreeSum Finset.univ e)
  let f := actualFirst B z W (d-1) x.val
  have hclosed := (actualFirst_quasi B z W).closed (r:=1) (p:=d-1) (x:=x.val) le_rfl x.property
  have hf : HigherReconstruction.Characteristic.ArrayGraded (wt false B.g) (d-1) f :=
    hclosed.1.1.2
  change f w j = 0
  by_contra hne
  have hgrade := hf w j (Finsupp.mem_support_iff.mpr hne)
  have ho : origin B.g w = degree B.g (List.ofFn a) := by
    simp only [w,origin,List.map_ofFn,Function.comp_def]
  have hq : charge false w = 2*degreeSum Finset.univ e := by
    change (2:ℤ)*(w.map Prod.snd).sum = 2*degreeSum Finset.univ e
    simp only [w,List.map_ofFn,Function.comp_def,List.sum_ofFn,degreeSum]
  rw [degree_wt,ho,hq] at hgrade
  change B.g b + 2*(t+degreeSum Finset.univ e) =
      degree B.g (List.ofFn a) + 2*degreeSum Finset.univ e + (d-1) at hgrade
  apply hn
  omega

#print axioms printedCFFirstActualWrongEvenGrade31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
