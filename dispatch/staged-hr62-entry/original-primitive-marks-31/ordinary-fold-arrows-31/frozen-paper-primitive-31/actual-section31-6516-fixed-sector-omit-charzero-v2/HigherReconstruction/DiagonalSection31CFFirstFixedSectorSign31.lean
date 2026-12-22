import HigherReconstruction.DiagonalNormalFilteredFirst

/-! The exact sector and suspension sign used by the original first
Taylor coefficient on one fixed exterior basis tuple. The two Laurent
exponents in the sector read, input and output, are not part of the
exterior label. The single sign is that from first_array_at. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
open CF.Array
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (B : Palette k I)

def printedCFFirstFixedExt31 (a : Fin n → B.S) (b : B.S) : ℤ :=
  Taylor.changeExt B (List.ofFn (fun i => (a i,(0:ℤ)))) (b,0)

omit [CharZero k] in
theorem printedCFFirstFixedExt_at31 (a : Fin n → B.S) (e : Fin n → ℤ)
    (b : B.S) (t : ℤ) :
    Taylor.changeExt B (List.ofFn (fun i => (a i,e i))) (b,t) =
      printedCFFirstFixedExt31 B a b := by
  simp only [printedCFFirstFixedExt31,Taylor.changeExt,Taylor.exterior,
    HigherReconstruction.BarTriangular.degree,List.map_ofFn,Function.comp_def]

theorem printedCFFirstActualAtFixedSector31 (z : Labels I) (W : ℕ) (d : ℤ)
    (x : Weight.space k I W (d-1) 1) (a : Fin n → B.S) (e : Fin n → ℤ)
    (b : B.S) (t : ℤ) :
    actualFirst B z W (d-1) x.val (List.ofFn (fun i => (a i,e i))) (b,t) =
      koszulSign k d * B.basic.repr
        ((CF.signedSection B d ((cutEquiv z W 1 d x (printedCFFirstFixedExt31 B a b)).val n)).val
          (letterTensor (B.basic ∘ (fun i => (a i,e i))))) (b,t) := by
  rw [actualFirst_at B z W le_rfl x]
  change (signedIso B W 1 d ((tailFirst B W 1).app d (cutEquiv z W 1 d x))).val
    (List.ofFn (fun i => (a i,e i))) (b,t) = _
  rw [first_array_at B z W x,printedCFFirstFixedExt_at31 B a e b t]

#print axioms printedCFFirstFixedExt_at31
#print axioms printedCFFirstActualAtFixedSector31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
