import HigherReconstruction.DiagonalAngularStarCross
import HigherReconstruction.DiagonalAngularStarLiteral
import HigherReconstruction.HHAngularGraphAnalytic
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

/- Instantiation at the actual symmetrized program fed to the filtered
algebraic comparison. Neither the extreme-degree tests nor the sign
identity require a polynomial Stokes assumption. -/
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
variable [LinearOrder K] {P : Palette k I} (C : Motion.Charts K P)

theorem schedule_map (j : Weight.Key I) :
    C.map [j] = C.program.mixed.row C.labels C.program.μ [j] := by
  rw [Motion.Charts.map,Grid.Sym.single]
  exact C.measure.table_mixed C.labels C.ground C.rows [j] (by simp)

theorem singleton_map (j : Weight.Key I) :
    C.map [j] = Cut.singleton P C.labels j := by
  rw [schedule_map]
  exact C.measure.first_all C.labels C.ground C.rows j

theorem packet_map (j : Weight.Key I) (w : Fin n → E P)
    (G : Decorated P 0 n)
    (hG : G ∈ (C.program.mixed.rows (b:=0) (fun _ => j) n).map Subtype.val) :
    G.toGraph = graph n ∧
    G.prefactor (signs P w) = Weight.χ k (Cut.reorderEuler C.labels j) *
      koszulSign k (Tau.original (aero j).1 (Tau.flags P G)
        (fun i => Taylor.internal P false (w i))) :=
  Tau.schedule P C.labels (fun _ => j) w G hG

theorem control_map (i j : I) (hij : i ≠ j) (r a b : ℤ) (hb : b ≠ 0) :
    let f := readTwo P (C.map [mixedKey i r])
    let X := period k a • (theta k i * theta k j)
    let Y := period k b • (1:Exterior k I)
    let T := period k a • theta k i
    f X Y = -(value j r a b) ∧ f Y X = value j r a b ∧ f Y X ≠ 0 ∧
    f T Y = period k (r+b+a) • ((2:k)⁻¹ • (b:k) • (1:Exterior k I)) := by
  rw [singleton_map]
  refine ⟨even_pair P C.labels i j hij r a b,reverse_pair P C.labels i j hij r a b,?_,
    odd_pair P C.labels i r a b⟩
  rw [reverse_pair P C.labels i j hij r a b]
  exact value_ne j r a b hb

theorem low_map (r : ℤ) (v : Fin 0 → E P) (w : Fin 1 → E P) :
    P.basic.repr.symm (C.map [⟨∅,r,0⟩] (List.ofFn v)) = period k r • (1 : Exterior k I) ∧
    P.basic.repr.symm (C.map [⟨{none},r,0⟩] (List.ofFn w)) =
      ((w 0).2:k) • period k r • P.basic (w 0) := by
  rw [singleton_map,singleton_map]
  exact ⟨singleton_empty P C.labels _ _,singleton_euler P C.labels _ _⟩

#print axioms schedule_map
#print axioms singleton_map
#print axioms packet_map
#print axioms control_map
#print axioms low_map

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

