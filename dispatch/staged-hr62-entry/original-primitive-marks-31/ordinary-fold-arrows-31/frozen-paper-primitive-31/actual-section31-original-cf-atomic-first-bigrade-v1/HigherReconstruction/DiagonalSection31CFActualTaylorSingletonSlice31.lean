import HigherReconstruction.DiagonalSection31CFActualNativeSameSupportBigrade31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfPositiveFilter31
import HigherReconstruction.HHAngularGraphAnalytic
import HigherReconstruction.DiagonalNormalSingletonProfile

/-! The literal first CF row, separately for each original monomial
key, preserves the THREE original slice indices on the full algebraic
even and odd cochains. The odd proof uses an actual even-grid support
witness for the same polynomial and labels, not typeclass filteredness. -/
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


open HigherReconstruction.OddRoof.Taylor
  (changeInt changeExt printedCFNativeSameSupportExt31)
open HigherReconstruction.OddRoof.Taylor.Prism (Slice change_of_grade)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

theorem printedCFActualTaylorEvenSingletonSlice31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (j : Key I) :
    Slice P false (Geometry.order j) (Geometry.intChange j) (Geometry.extChange j)
      (TaylorAt A o P [j]) := by
  rw [TaylorAt_positive A o P [j] (List.cons_ne_nil _ _)]
  change Slice P false (Geometry.order j) (Geometry.intChange j) (Geometry.extChange j)
    (Grid.Sym.average ((Cubic.selected A o P).program.table o) [j])
  rw [Grid.Sym.single]
  intro w z hz
  have h := Cut.singleton_support P o j hz
  exact ⟨h.1.symm,h.2.1,h.2.2⟩

theorem printedCFActualTaylorOddSingletonSlice31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (j : Key I) :
    Slice P true (Geometry.order j) (Geometry.intChange j) (Geometry.extChange j)
      (printedCFActualTaylorHalf31 A o P [j]) := by
  intro w z hz
  obtain ⟨y,hy,hpoly⟩ := printedCFActualTaylorHalfSupportLift31 A o P [j] w z hz
  obtain ⟨e,he⟩ := printedCFActualTaylorColumnEvenWitness31 A o P [j] (fun i => (w.get i).1) y hpoly
  let v : List (E P) := List.ofFn (fun p => ((w.get p).1,e p))
  let x : E P := (y.1,y.2+∑ p,e p)
  have hv : v.map Prod.fst = w.map Prod.fst := by
    simpa only [v,List.map_ofFn,Function.comp_def] using
      congrArg (List.map Prod.fst) (List.ofFn_get w)
  have hzy := congrArg (Prod.fst : E P → P.S) hy
  have hzx : x.1 = z.1 := hzy
  have hs : x ∈ (TaylorAt A o P [j] v).support := Finsupp.mem_support_iff.mpr he
  obtain ⟨hn,_,hExt⟩ := printedCFActualTaylorEvenSingletonSlice31 A o P j v x hs
  have hlen : v.length = w.length := by
    simpa only [List.length_map] using congrArg List.length hv
  have hArity : (w.length:ℤ) = Geometry.order j := by rwa [hlen] at hn
  have hIndex : Grid.index [j] = Grid.deg j := by simp [Grid.index]
  have hInt := change_of_grade P (printedCFActualTaylorHalfArrayGrade31 A o P [j]) hz
  rw [hIndex,hArity] at hInt
  exact ⟨hArity,hInt,(printedCFNativeSameSupportExt31 P hv hzx).symm.trans hExt⟩

#print axioms printedCFActualTaylorEvenSingletonSlice31
#print axioms printedCFActualTaylorOddSingletonSlice31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
