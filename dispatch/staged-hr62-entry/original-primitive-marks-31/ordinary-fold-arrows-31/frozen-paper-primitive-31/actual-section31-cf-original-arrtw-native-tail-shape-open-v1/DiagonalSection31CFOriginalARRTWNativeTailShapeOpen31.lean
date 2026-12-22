import HigherReconstruction.DiagonalSection31CFOriginalARRTWShapeNeighborhood31

/-! Use exactly the same raw graft reads, before packaging the
relative-sector subtype or the compactification value. The common
prefix radii remain strictly positive only on the open stratum. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalNativeTailShape_open31
    (Z : CF31ARRTWOriginalTails31 b n) (S : CF31ARRTWRetainedSubset31 b n)
    (x : Chart ℝ b n) (U : CFConfPlus31 ℝ b n) (P : List CF31MagnifyingStep)
    (pos : ∀ a ∈ P, 0 < a.2)
    (read : ∀ i : ↥S.val, cf31DoubleOpenPoint U i.val =
      cf31GraftPath (P ++ (Z S i.val).map (fun a => (a.1 x,a.2 x))) 0)
    (i : ↥S.val) :
    cf31ARRTWOriginalTailShape31 Z S i x = (cf31ARRTWOpenEllipsoid31 U S).val i := by
  let T : CFDoubleLabels31 b n → List CF31MagnifyingStep :=
    fun j => (Z S j).map (fun a => (a.1 x,a.2 x))
  have r (j : CFDoubleLabels31 b n) (hj : j ∈ S.val) :
      cf31DoubleOpenPoint U j = cf31GraftPath (P ++ T j) 0 := read ⟨j,hj⟩
  have e : (cf31ARRTWOpenEllipsoid31 U S).val i =
      cf31ARRTWClusterShape31 S.val (fun j => cf31GraftPath (T j) 0) i.val :=
    cf31ARRTWOpenEllipsoid_ofGraftPrefix31 U S P pos T r i
  exact e.symm

#print axioms cf31ARRTWOriginalNativeTailShape_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
