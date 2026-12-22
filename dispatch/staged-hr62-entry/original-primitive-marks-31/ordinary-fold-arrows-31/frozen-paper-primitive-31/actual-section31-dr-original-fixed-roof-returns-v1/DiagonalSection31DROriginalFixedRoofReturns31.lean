import HigherReconstruction.DiagonalSection31DROriginalHochFixedOddModels31
import HigherReconstruction.DiagonalSection31DROriginalFixedStrictPointCompare31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneArc31

/-! The frozen strict roof by the actual two all-simplex maps. A
Dolgushev–Rogers inverse is requested on each of those maps, never
on a different map agreeing only at the original vertices. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

theorem originalFixedRoofReturns31 (P : Palette k I) (W : ℕ)
    (hOdd : Nonempty (Inverse (originalFixedToOddMCMap31 P W)))
    (hEven : Nonempty (Inverse (originalFixedToEvenMCMap31 P W))) :
    Nonempty (DR.Sketch.Return
      (X:=DR.arrays P .fixed (W:ℤ)) (Y:=DR.arrays P .odd (W:ℤ))
      (DR.straight (inclusion_DR P (W:ℤ)))) ∧
    Nonempty (DR.Sketch.Return
      (X:=DR.arrays P .fixed (W:ℤ)) (Y:=DR.arrays P .even (W:ℤ))
      (DR.straight (literal_DR P (W:ℤ)))) := by
  obtain ⟨iOdd⟩ := hOdd
  obtain ⟨iEven⟩ := hEven
  let a : Model (DR.arrays P .fixed (W:ℤ)) (originalHochSideMC31 P .fixed W) :=
    originalFixedHochMCModel31 P W
  let b : Model (DR.arrays P .odd (W:ℤ)) (originalHochSideMC31 P .odd W) :=
    originalOddHochMCModel31 P W
  let c : Model (DR.arrays P .even (W:ℤ)) (hochMC P W) :=
    DR.Simplicial.hochschild (X:=hochMC P W) (nativeHochEvenPointEquiv31 P W)
      (nativeHochEvenOmegaOneEquiv31 P W)
  have ho (u : DR.Vert P .fixed (W:ℤ)) :
      b.pts (DR.straight (inclusion_DR P (W:ℤ)) u) =
        (originalFixedToOddMCMap31 P W).app 0 (a.pts u) :=
    (originalFixedToOddMCMap_point31 P W u).symm
  have he (u : DR.Vert P .fixed (W:ℤ)) :
      c.pts (DR.straight (literal_DR P (W:ℤ)) u) =
        (originalFixedToEvenMCMap31 P W).app 0 (a.pts u) :=
    (originalFixedToEvenMCMap_point31 P W u).symm
  exact ⟨DR.Simplicial.realize a b (originalFixedToOddMCMap31 P W) iOdd
    (DR.straight (inclusion_DR P (W:ℤ))) ho,
    DR.Simplicial.realize a c (originalFixedToEvenMCMap31 P W) iEven
      (DR.straight (literal_DR P (W:ℤ))) he⟩

#print axioms originalFixedRoofReturns31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
