import HigherReconstruction.DiagonalSection31CFOriginalDoubledHarmonicProjection31
import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import Mathlib.Topology.ContinuousOn

/-! Restrict the polynomial circle read to the closure of the actual
doubled coordinate vectors of the increasing ground chamber. We work
in the ambient real product. Comparing this closure with the product
of closed direction circles and ratio intervals and implementing the
quotient embedding are separate steps. In particular this is not a
smooth manifold-with-corners construction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b n : ℕ}

def cf31OriginalOrderedDoubledClosure (b n : ℕ) : Set (CFDoubleOpenCoordinates31 b n) :=
  closure (Set.range (cf31DoubleOpenCoordinates (b := b) (m := n)))

def cf31OriginalDoubledInteriorPoint (U : CFConfPlus31 ℝ b n) :
    cf31OriginalOrderedDoubledClosure b n :=
  ⟨cf31DoubleOpenCoordinates U, subset_closure ⟨U, rfl⟩⟩

def cf31OriginalDoubledClosurePhase (G : Graph b n) (e : Slot b n) :
    cf31OriginalOrderedDoubledClosure b n → ℝ × ℝ :=
  fun x => cf31DoubleHarmonicPhase G e x.val

theorem cf31OriginalDoubledClosurePhase_continuous31 (G : Graph b n) (e : Slot b n) :
    Continuous (cf31OriginalDoubledClosurePhase G e) :=
  (cf31DoubleHarmonicPhase_coordinateContinuous31 G e).comp continuous_subtype_val

theorem cf31OriginalDoubledClosurePhase_openOrbit31 (G : Graph b n) (e : Slot b n)
    (U : CFConfPlus31 ℝ b n) :
    cf31OriginalDoubledClosurePhase G e (cf31OriginalDoubledInteriorPoint U) =
      cf31OrbitEdgePhase G e (Quotient.mk _ U) :=
  (cf31DoubleHarmonicPhase_coordinateRead31 G e U).trans (cf31OrbitEdgePhase_mk G e U).symm

theorem cf31OriginalDoubledClosurePhase_unit31 (G : Graph b n) (e : Slot b n)
    (x : cf31OriginalOrderedDoubledClosure b n) :
    radius (cf31OriginalDoubledClosurePhase G e x) = 1 := by
  let f : CFDoubleOpenCoordinates31 b n → ℝ :=
    fun z => radius (cf31DoubleHarmonicPhase G e z)
  have hrad : Continuous (radius : ℝ × ℝ → ℝ) :=
    (continuous_fst.mul continuous_fst).add (continuous_snd.mul continuous_snd)
  have hf : Continuous f := hrad.comp (cf31DoubleHarmonicPhase_coordinateContinuous31 G e)
  have hc : IsClosed {z | f z = (1 : ℝ)} := isClosed_eq hf continuous_const
  have hinc : Set.range (cf31DoubleOpenCoordinates (b := b) (m := n)) ⊆ {z | f z = (1 : ℝ)} := by
    rintro _ ⟨U, rfl⟩
    change radius (cf31DoubleHarmonicPhase G e (cf31DoubleOpenCoordinates U)) = 1
    rw [cf31DoubleHarmonicPhase_coordinateRead31 G e U]
    have hgap := cf31ConfEdge_radii_pos G e U
    let a := cf31UnitPhase (U.air (G.src e) - cf31ConfVertex U (G.dst e))
    let c := cf31UnitPhase (bar (U.air (G.src e)) - cf31ConfVertex U (G.dst e))
    have ha : radius a = 1 := cf31UnitPhase_radius _ hgap.1
    have hc' : radius c = 1 := cf31UnitPhase_radius _ hgap.2
    change radius (cf31PhaseMul a (bar c)) = 1
    have he : radius (cf31PhaseMul a (bar c)) = radius a * radius c := by
      change (a.1*c.1 - a.2*(-c.2))*(a.1*c.1 - a.2*(-c.2)) +
        (a.2*c.1 + a.1*(-c.2))*(a.2*c.1 + a.1*(-c.2)) =
          (a.1*a.1 + a.2*a.2)*(c.1*c.1 + c.2*c.2)
      ring
    rw [he, ha, hc', one_mul]
  exact (closure_minimal hinc hc) x.property

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31OriginalDoubledClosurePhase_continuous31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31OriginalDoubledClosurePhase_openOrbit31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.cf31OriginalDoubledClosurePhase_unit31
