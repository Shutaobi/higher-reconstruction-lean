import HigherReconstruction.PaperJoins.Sec031PhysicalCF9OnTruePointedPositiveNorm

/-! Which FINITE homogeneous physical input is actually tested by a single
cf9PhysicalTopLinear31 W o dg df?  No Q-morphism hypothesis or graph weight
identity is required for this basis comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open PolyComparison.Flow PolyComparison Grid Grid.CFSource
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

/-- Unlike arbitrary Laurent power series, v here has a finite ordinary
monomial expansion. On this precise carrier the log-polynomial condition
and homogeneous CF degree can be checked directly on the ORIGINAL slots. -/
theorem cf9FinitePhysicalSourceSector31 [CharZero k] (o : Weight.Labels I) (d : ℤ) (v : LP k I)
    (hv : v ∈ LinearMap.range (Finsupp.linearCombination k (Grid.CFSource.ordinary k o))) :
    (∃ c : Weight.Key I →₀ k, Finsupp.linearCombination k (Grid.CFSource.ordinary k o) c = v ∧
      ∀ j ∈ c.support, 0 ≤ j.r ∧ Grid.deg j+1=d) ↔
    ∀ j : Weight.Key I, Weight.entry (rise j (Weight.eta j.s)) v ≠ 0 →
      0 ≤ j.r ∧ Grid.deg j+1=d := by
  constructor
  · rintro ⟨c,rfl,hc⟩ j hj
    rw [cf9Ordinary_finiteRead31] at hj
    exact hc j (Finsupp.mem_support_iff.mpr hj)
  · intro h
    obtain ⟨c,hc⟩ := hv
    refine ⟨c,hc,?_⟩
    intro j hj
    apply h j
    rw [← hc,cf9Ordinary_finiteRead31]
    exact Finsupp.mem_support_iff.mp hj

/-- Every chosen unshifted generator is a physical wedge and every physical
wedge is in its finite span. No equality between the two chosen palettes. -/
theorem cf9PhysicalGroundWedgeSpan31 (P : Palette k I) :
    Submodule.span k P.S = Submodule.span k (Set.range (Unary.wedge (I:=I) k)) :=
  le_antisymm (Submodule.span_mono P.word) (Submodule.span_le.mpr P.span)

/-- EACH integer period layer of the chosen palette, not a comparison
of two different selected bases.  On the polynomial chart take r >= 0. -/
theorem cf9PhysicalGroundLayer31 [CharZero k] (P : Palette k I) (r : ℤ) :
    Submodule.span k (Set.range (fun a : P.S => P.basic (a,r))) =
    Submodule.span k (Set.range (fun w : List I => period k r • Unary.wedge k w)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨a,rfl⟩
    obtain ⟨w,hw⟩ := P.word a.property
    apply Submodule.subset_span
    refine ⟨w,?_⟩
    change period k r • Unary.wedge k w = P.basic (a,r)
    rw [P.basic_eq]
    change period k r • Unary.wedge k w = period k r • (a : Exterior k I)
    exact congrArg (fun z : Exterior k I => period k r • z) hw
  · let V := Submodule.span k (Set.range (fun a : P.S => P.basic (a,r)))
    let T : Exterior k I →ₗ[k] Exterior k I :=
      period k r • (LinearMap.id : Exterior k I →ₗ[k] Exterior k I)
    have hs : P.S ⊆ (V.comap T : Set (Exterior k I)) := by
      intro x hx
      change period k r • x ∈ V
      have hx' : P.basic (⟨x,hx⟩,r) ∈ V := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
      rw [P.basic_eq] at hx'
      exact hx'
    have hV : Submodule.span k P.S ≤ V.comap T := Submodule.span_le.mpr hs
    apply Submodule.span_le.mpr
    rintro y ⟨w,rfl⟩
    exact hV (P.span ⟨w,rfl⟩)

#print axioms cf9PhysicalGroundLayer31
#print axioms cf9FinitePhysicalSourceSector31
#print axioms cf9PhysicalGroundWedgeSpan31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end