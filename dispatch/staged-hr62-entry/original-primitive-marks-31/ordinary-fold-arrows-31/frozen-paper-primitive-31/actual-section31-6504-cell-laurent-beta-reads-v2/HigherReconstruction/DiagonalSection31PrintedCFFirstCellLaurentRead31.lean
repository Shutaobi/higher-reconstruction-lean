import HigherReconstruction.DiagonalSection31PrintedCFFirstCellOrderRead31

/-! Laurent coefficient read of one actual HKR cell from signedSection.
Only its own permutation average is used. Thus the cell's Laurent
coefficient polynomial is read from the original termWith, before any
assembly, half substitution, or inference about the whole Taylor map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open Laurent
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

theorem printedCFFirstCellLaurentRow31 (d : ℤ)
    (x : cellFunction (regular (evenBar k I)) I n d) (m : Cell I n) (a : Fin n → P.S) :
    Row (Finset.univ : Finset (Fin n))
      (fun e => cellLift P d x m (letterTensor (fun i => P.basic (a i,e i)))) := by
  classical
  have orders (s : Finset (Equiv.Perm (Fin n))) :
      Row (Finset.univ : Finset (Fin n))
        (fun e => ∑ σ ∈ s, signedOrder P (m.word ∘ σ)
          (letterTensor (fun i => P.basic (a i,e i)))) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (Laurent.Row.empty (k:=k) (I:=I) (Finset.univ : Finset (Fin n)))
    | insert σ s hs ih =>
        simp only [Finset.sum_insert hs]
        exact (printedCFFirstCellOrderLaurent31 P (m.word ∘ σ) a).add ih
  have haverage : Row (Finset.univ : Finset (Fin n))
      (fun e => average P m.word (letterTensor (fun i => P.basic (a i,e i)))) := by
    simpa only [average,LinearMap.smul_apply,LinearMap.sum_apply] using
      (orders Finset.univ).scale (((n.factorial:k))⁻¹)
  obtain ⟨g,hg,hr⟩ := haverage
  let A : Exterior k I := x.val m * coordU k I (-(m.count none:ℤ))
  refine ⟨fun e => A * g e,hg.post (LinearMap.mulLeft k A),?_⟩
  intro e
  change termWith P A m.word (letterTensor (fun i => P.basic (a i,e i))) = _
  have he : average P m.word (letterTensor (fun i => P.basic (a i,e i))) =
      period k (degreeSum Finset.univ e) • g e := hr e
  rw [termWith_apply,he,mul_smul_comm]

theorem printedCFFirstCellCoeffLaurent31 (d : ℤ)
    (x : cellFunction (regular (evenBar k I)) I n d) (m : Cell I n) (a : Fin n → P.S)
    (y : P.S × ℤ) :
    ∃ F : MvPolynomial (Fin n) k, ∀ (e : Fin n → ℤ),
      P.basic.repr
        (period k (-degreeSum Finset.univ e) •
          cellLift P d x m (letterTensor (fun i => P.basic (a i,e i)))) y = atZ e F := by
  obtain ⟨g,hg,hr⟩ := printedCFFirstCellLaurentRow31 P d x m a
  obtain ⟨F,hF⟩ := hg.coordinate (P.basic.coord y)
  refine ⟨F,fun e => ?_⟩
  change P.basic.coord y (period k (-degreeSum Finset.univ e) •
    cellLift P d x m (letterTensor (fun i => P.basic (a i,e i)))) = _
  have he : cellLift P d x m (letterTensor (fun i => P.basic (a i,e i))) =
      period k (degreeSum Finset.univ e) • g e := hr e
  rw [he,undo]
  exact hF e

#print axioms printedCFFirstCellLaurentRow31
#print axioms printedCFFirstCellCoeffLaurent31
end HigherReconstruction.ContactFormal.HKR.CF
