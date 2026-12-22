import HigherReconstruction.NQLive
import HigherReconstruction.HHCOSTauPath

/-!
# The actual comparison in the displayed target τ≤0 End(ΓM)

The strict map at the chosen free object is not declared to land
strictly in End(ΓM). Postcompose its canonical connective factor
with the good truncation of the *selected* interval zigzag.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.FreeComponent
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open Periodic.Cat Periodic.Cat.DG HHBarMap.DGSide
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 220000
variable {k R M V : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
variable {K : Cat.Perfect.{0,1} k} {e : V ≃ₗ[R] (R × M)} (r : FreeComponent K e)

def connective : Zigzag (full ((C R M).data k)) (r.sg.B.endDG (r.Γ M)).tau :=
  ((Zigzag.nil (full ((C R M).data k))).fwd (r.booth.edge (full_nonpositive _))).concat r.comparisonAt.target.tau

theorem connective_read (i : ℤ) (hi : i ≤ 0) (x : H (full ((C R M).data k)) i) :
    (r.sg.B.endDG (r.Γ M)).incl.onH i (r.connective.equiv i x) =
      r.comparisonAt.target.equiv i (r.booth.xi.onH i x) := by
  have b : (r.booth.edge (full_nonpositive _)).equiv i x =
      (r.endpoint.inclEquiv i hi).symm (r.booth.xi.onH i x) := by
    apply (r.endpoint.inclEquiv i hi).injective
    rw [LinearEquiv.apply_symm_apply]
    change r.endpoint.incl.onH i ((r.booth.factor (full_nonpositive _)).onH i x) = _
    rw [← StrictDG.thenMap_H,r.booth.square]
  rw [connective,Zigzag.concat_equiv,Zigzag.equiv_fwd,Zigzag.equiv_nil,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.refl_apply,b,
    Zigzag.tau_equiv _ i hi]
  exact ((r.sg.B.endDG (r.Γ M)).inclEquiv i hi).apply_symm_apply _

theorem on_object (i : ℤ) (hi : i ≤ 0) (x : H (full ((C R M).data k)) i) :
    r.sg.B.cohom (r.Γ M) (r.Γ M) i ((r.sg.B.endDG (r.Γ M)).incl.onH i (r.connective.equiv i x)) =
      r.reduced.transport i (r.sg.B.cohom (r.f r.Q) (r.f r.Q) i (r.booth.xi.onH i x)) := by
  rw [r.connective_read i hi]
  exact r.arrow.originalAt_target r.src r.gen r.comparison r.reduced i _

theorem marked_connective (h : r.onCoefficients) (x : H (full ((C R M).data k)) 0) :
    r.sg.B.cohom (r.Γ M) (r.Γ M) 0 ((r.sg.B.endDG (r.Γ M)).incl.onH 0 (r.connective.equiv 0 x)) =
      r.image.stableClass ((actual k).symm (fullH0 ((C R M).data k) x)) := by
  rw [r.connective_read 0 le_rfl]
  exact r.zero_read h x

/-- The unsliced statement preceding the finite-end cut. The generated
subcategory is literally thick(ΓM); the choice of column is not visible. -/
theorem recovered (w : PeriodUnit r.endpoint (-2)) :
    Nonempty (Cat.Path (K.model (full ((C R M).data k))).Z
      (r.sg.B.full (r.sg.G.thickOf (r.Γ M))).world) := by
  obtain ⟨p,d⟩ := K.identify r.keller r.gen r.comparisonAt.source
  obtain ⟨j⟩ := p.localize r.model _ d
  obtain ⟨q⟩ := r.universal.recover (r.comparisonAt.action w)
  rw [← r.reduced.thick_eq]
  exact ⟨j.symm.comp q.path⟩

end HigherReconstruction.PeifferBar.Adjoined.FreeComponent
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.connective
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.connective_read
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.on_object
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.marked_connective
#print axioms HigherReconstruction.PeifferBar.Adjoined.FreeComponent.recovered
