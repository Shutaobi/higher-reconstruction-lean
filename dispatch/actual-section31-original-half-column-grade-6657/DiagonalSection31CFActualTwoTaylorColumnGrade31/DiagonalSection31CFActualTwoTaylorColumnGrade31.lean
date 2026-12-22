import HigherReconstruction.DiagonalSection31CFActualTwoTaylorEvenAt31

/-! The actual even Taylor homogeneity forces the supported polynomial
coefficient to have the SAME suspended origin degree after the common
ground Laurent exponent is removed. This is a polynomial identity on
the whole integral grid, not a new gradedness assumption on the symbol. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators


variable {n : ℕ}

theorem printedCFTwoTaylorColumnGrade31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (i j : Key I) (a : Fin n → P.S) (y : E P)
    (hy : printedCFTwoTaylorColumn31 A o P i j a y ≠ 0) :
    P.g y.1 + 2*y.2 = degree P.g (List.ofFn a) + Grid.index [i,j] := by
  by_contra hn
  apply hy
  apply nat_grid
  intro u
  let e : Fin n → ℤ := fun p => (u p:ℤ)
  let w : List (E P) := List.ofFn (fun p => (a p,e p))
  let z : E P := (y.1,y.2+∑ p,e p)
  have hz : TaylorAt A o P [i,j] w z = 0 := by
    by_contra hz'
    have htyped : HigherReconstruction.Characteristic.ArrayGraded
        (wt false P.g) (Grid.index [i,j]) (TaylorAt A o P [i,j]) :=
      taylor_typed A o P [i,j]
    have hh := htyped w z (Finsupp.mem_support_iff.mpr hz')
    have ho : origin P.g w = degree P.g (List.ofFn a) := by
      simp only [w,origin,List.map_ofFn,Function.comp_def]
    have hq : charge false w = 2*(∑ p,e p) := by
      change (2:ℤ)*(w.map Prod.snd).sum = 2*(∑ p,e p)
      simp only [w,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [degree_wt,ho,hq] at hh
    change P.g y.1 + 2*(y.2+∑ p,e p) =
        degree P.g (List.ofFn a) + 2*(∑ p,e p) + Grid.index [i,j] at hh
    exact hn (by omega)
  change MvPolynomial.eval (fun p => (e p:k)) (printedCFTwoTaylorColumn31 A o P i j a y) = 0
  exact (printedCFTwoTaylorColumnEvenAt31 A o P i j a e y).symm.trans hz

#print axioms printedCFTwoTaylorColumnGrade31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
