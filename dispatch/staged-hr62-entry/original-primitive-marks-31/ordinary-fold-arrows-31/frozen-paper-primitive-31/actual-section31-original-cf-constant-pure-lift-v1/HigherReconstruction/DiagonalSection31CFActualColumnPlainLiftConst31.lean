import HigherReconstruction.DiagonalSection31CFActualTaylorEvenAt31
import HigherReconstruction.HHBarUnfoldLaurent

/-! The actual dephased original column of a constant-relative-period native lift. -/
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
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open scoped Classical

theorem printedCFActualColumnPlainLiftConst31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (f : List P.S → Letters k P.S) (w : List (E P)) (p : ℤ)
    (h : TaylorAt A o P js = lift false P.g P.g p f) (y : E P) :
    printedCFActualTaylorColumn31 A o P js (fun i => (w.get i).1) y =
      MvPolynomial.C (move false P.g (origin P.g w+p) (f (w.map Prod.fst)) y) := by
  apply sub_eq_zero.mp
  apply nat_grid
  intro q
  let e : Fin w.length → ℤ := fun i => (q i:ℤ)
  let a : Fin w.length → P.S := fun i => (w.get i).1
  let v : List (E P) := List.ofFn (fun i => (a i,e i))
  let r : ℤ := ∑ i,e i
  let X := move false P.g (origin P.g w+p) (f (w.map Prod.fst))
  have hv : v.map Prod.fst = w.map Prod.fst := by
    simpa only [v,a,List.map_ofFn,Function.comp_def] using
      congrArg (List.map Prod.fst) (List.ofFn_get w)
  have hs : (v.map Prod.snd).sum = r := by
    simp only [v,r,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have hread := printedCFActualTaylorColumnEvenAt31 A o P js a e y
  change TaylorAt A o P js v (y.1,y.2+r) =
    MvPolynomial.eval (fun i => (e i:k)) (printedCFActualTaylorColumn31 A o P js a y) at hread
  have hbase : lift false P.g P.g p f v = shift r X := by
    rw [lift_even, hv, hs, lift_plain]
    rfl
  have hi : Function.Injective (fun x : E P => (x.1,x.2+r)) := by
    intro b c he
    change (b.1,b.2+r) = (c.1,c.2+r) at he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (add_right_cancel he.2)
  have hz : shift r X (y.1,y.2+r) = X y := by
    simpa only [shift,Finsupp.lmapDomain_apply] using Finsupp.mapDomain_apply hi X y
  rw [h,hbase,hz] at hread
  change MvPolynomial.eval (fun i => (e i:k)) (printedCFActualTaylorColumn31 A o P js a y -
    MvPolynomial.C (X y)) = 0
  rw [map_sub,MvPolynomial.eval_C,← hread,sub_self]

#print axioms printedCFActualColumnPlainLiftConst31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
