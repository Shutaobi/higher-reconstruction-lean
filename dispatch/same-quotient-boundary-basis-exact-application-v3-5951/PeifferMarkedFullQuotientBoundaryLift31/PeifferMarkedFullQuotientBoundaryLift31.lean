import HigherReconstruction.PeifferMarkedFullQuotientUnary31

/-! Split the actual graded differential onto its actual boundary
submodule. This choice is a proved linear right inverse, with no new
crossed-extension Choice or transferred A-infinity structure. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

abbrev MarkedFullBoundary31 (l : ℤ) :=
  At.boundaries (full W).W (full W).d l

def markedFullBoundaryD31 (l : ℤ) :
    ↥((full W).W (l-1)) →ₗ[k] ↥(MarkedFullBoundary31 W l) where
  toFun a := by
    let z : MarkedFullCycle31 W l := ⟨(full W).d a.val, by
      refine ⟨?_, (full W).valid.square a.val⟩
      simpa only [sub_add_cancel] using (full W).valid.shift a.property⟩
    exact ⟨z,a.val,a.property,rfl⟩
  map_add' a b := Subtype.ext (Subtype.ext (map_add (full W).d a.val b.val))
  map_smul' r a := Subtype.ext (Subtype.ext (map_smul (full W).d r a.val))

theorem markedFullBoundaryD_surjective31 (l : ℤ) :
    Function.Surjective (markedFullBoundaryD31 W l) := by
  intro b
  obtain ⟨a,ha,he⟩ := b.property
  exact ⟨⟨a,ha⟩, Subtype.ext (Subtype.ext he)⟩

private theorem markedFullBoundaryLift_exists31 (l : ℤ) :
    ∃ h : ↥(MarkedFullBoundary31 W l) →ₗ[k] ↥((full W).W (l-1)),
      (markedFullBoundaryD31 W l).comp h = LinearMap.id := by
  classical
  let b := Module.Basis.ofVectorSpace k ↥(MarkedFullBoundary31 W l)
  let r := b.constr k (fun i => (markedFullBoundaryD_surjective31 W l (b i)).choose)
  refine ⟨r, ?_⟩
  apply b.ext
  intro i
  change markedFullBoundaryD31 W l
    ((b.constr k (fun j => (markedFullBoundaryD_surjective31 W l (b j)).choose)) (b i)) = b i
  rw [Module.Basis.constr_basis]
  exact (markedFullBoundaryD_surjective31 W l (b i)).choose_spec

def markedFullBoundaryLift31 (l : ℤ) :
    ↥(MarkedFullBoundary31 W l) →ₗ[k] ↥((full W).W (l-1)) :=
  (markedFullBoundaryLift_exists31 W l).choose

theorem markedFullBoundaryLift_read31 (l : ℤ) (b : MarkedFullBoundary31 W l) :
    (full W).d (markedFullBoundaryLift31 W l b).val = b.val.val :=
  congrArg (fun z : MarkedFullBoundary31 W l => z.val.val)
    (LinearMap.congr_fun (markedFullBoundaryLift_exists31 W l).choose_spec b)

#print axioms markedFullBoundaryD_surjective31
#print axioms markedFullBoundaryLift_read31
end HigherReconstruction.PeifferBar.Adjoined
