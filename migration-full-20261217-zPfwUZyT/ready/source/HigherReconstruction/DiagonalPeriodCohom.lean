import HigherReconstruction.DiagonalPeriodTable
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
open HigherReconstruction.PointRecovery.Morita
open DiagonalTower DiagonalWeights DiagonalEnriched
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
    {X Y Z : O} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000


namespace Chains
variable (A : Chains k O)
open HigherReconstruction.HHBarMap.DGSide

/-- The old cycles are an intersection in the total space, the new
ones a kernel in a graded slice. This identifies the two, inclusively. -/
def unpack (X Y : O) (n : ℤ) :
    A.table.ZMap X Y n ≃ₗ[k] A.Cy X Y n where
  toFun x := ⟨x.val.val, x.val.property,congrArg Subtype.val
    (show (A.table.hom X Y).d n x.val = 0 from x.property)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,Subtype.ext x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zero_iff (x : A.table.ZMap X Y n) :
    DiagonalClasses.cls (A.table.hom X Y) n x = 0 ↔ A.cls X Y n (A.unpack X Y n x)=0 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, n=i+1 := ⟨n-1,by omega⟩
  rw [Chains.cls,At.zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change x.val ∈ boundaries (A.table.hom X Y) (i+1) ↔
    ∃ a ∈ A.raw.space k X Y (i+1-1), A.d X Y a = x.val.val
  rw [boundary_at,add_sub_cancel_right]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.val,a.property,congrArg Subtype.val h⟩
  · rintro ⟨a,e,h⟩
    exact ⟨⟨a,e⟩,Subtype.ext h⟩

def changeH (X Y : O) (n : ℤ) : A.table.Hom X Y n →ₗ[k] A.H X Y n :=
  (exacts (A.table.hom X Y) n).mapQ _ (A.unpack X Y n).toLinearMap (by
    intro x hx
    have h := (A.zero_iff x).mp ((Submodule.Quotient.mk_eq_zero _).mpr hx)
    exact (Submodule.Quotient.mk_eq_zero (At.boundaries (A.raw.space k X Y) (A.d X Y) n)).mp h)

theorem changeH_bij (X Y : O) (n : ℤ) : Function.Bijective (A.changeH X Y n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
    exact (A.zero_iff x).mpr
  · intro y
    obtain ⟨y,rfl⟩ := (At.boundaries _ _ _).mkQ_surjective y
    obtain ⟨z,rfl⟩ := (A.unpack X Y n).surjective y
    exact ⟨DiagonalClasses.cls (A.table.hom X Y) n z,rfl⟩

#print axioms zero_iff
#print axioms changeH_bij
end Chains
end HigherReconstruction.Periodic.Cat
end
