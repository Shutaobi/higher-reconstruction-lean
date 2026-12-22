import HigherReconstruction.DiagonalSection31CFActualFixedTaylorFiniteCurvatureTail31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorCurvatureContinuity31

/-! The actual fixed/odd Taylor vertex is Maurer--Cartan for every
positive source MC vertex. It is the already-used factorial adic star;
no DR vertex-curvature witness or cubic scalar special case is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open Finset
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

theorem FixedCompletedTaylorData31.fixedStarMC31 (T : FixedCompletedTaylorData31 P o W)
    (x : Left o W k) :
    MC P .fixed (W:ℤ) (T.star x.val ((Weight.point_iff o x.val).mp x.property).1) := by
  let hx := ((Weight.point_iff o x.val).mp x.property).1
  let f := T.star x.val hx
  have spec : f ∈ Pos P .fixed (W:ℤ) 1 ∧ Reaches P .fixed (W:ℤ) 1 (T.pointRow x.val) f :=
    atOne_spec P ⟨T.pointRow x.val,T.pointRowAdic hx⟩
  refine ⟨spec.1,?_⟩
  apply separated P (j:=.fixed) (M:=(W:ℤ)) (p:=2)
  intro m
  obtain ⟨N,hN⟩ := spec.2 m
  let n := max N (m+1)
  let z : Arrays P := ∑ i ∈ range (n+1), T.dividedValue31 x.val i
  have read : z = ∑ i ∈ range n,T.pointRow x.val i := T.dividedBlockRead31 x.val n
  have hz : z ∈ Pos P .fixed (W:ℤ) 1 := by
    rw [read]
    exact partial_mem P (T.pointRowAdic hx) n
  have sub : f-z ∈ tail P .fixed (W:ℤ) ((m:ℤ)+1) 1 := by
    rw [read]
    exact hN n (le_max_left _ _)
  have subC := fixedTaylorCurvatureContinuity31 spec.1 hz sub
  have hc : curvature P .fixed z ∈ tail P .fixed (W:ℤ) ((m:ℤ)+1) 2 := by
    have hn : m+1 ≤ n := le_max_right _ _
    exact tail_mono P (by omega : (m:ℤ)+1 ≤ ↑(n+1:ℕ)) (T.finiteCurvatureTail31 x (n+1))
  simpa only [sub_add_cancel] using Submodule.add_mem _ subC hc

theorem FixedCompletedTaylorData31.oddStarMC31 (T : FixedCompletedTaylorData31 P o W)
    (x : Left o W k) :
    MC P .odd (W:ℤ) (T.star x.val ((Weight.point_iff o x.val).mp x.property).1) :=
  ⟨tail_include P (T.fixedStarMC31 x).1,(T.fixedStarMC31 x).2⟩

#print axioms FixedCompletedTaylorData31.fixedStarMC31
#print axioms FixedCompletedTaylorData31.oddStarMC31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
