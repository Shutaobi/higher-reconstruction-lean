import HigherReconstruction.OddRoofDRTaylorCanonicalCut

/-! Every cut used by the actual source Taylor formula is injective,
including the transported cuts at both endpoints. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorCanonicalCut
open DiscChart
open scoped TensorProduct Classical
set_option Elab.async false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 125000

variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] {W : ℕ}
local notation "A" => Mixed.Grade k I W 1
local notation "J" => SourcePair.SourceFixed k I W

theorem source_fixed_cut_injective (l r : ℕ) :
    Function.Injective (SourcePair.fixedCut (k:=k) (I:=I) (W:=W) (a:=l) (b:=r)) := by
  intro x y h
  have e := congrArg (TensorProduct.map (J l).subtype (J r).subtype) h
  rw [SourcePair.fixedCut_read,SourcePair.fixedCut_read] at e
  exact Subtype.ext ((SourcePair.split (k:=k) (I:=I) (W:=W) 1 l r).injective e)

theorem source_cut_injective (n : ℕ) (a : Fin (n+1)) :
    Function.Injective (cut (k:=k) (I:=I) (W:=W) n a) := by
  intro x y h
  let e := (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)).symm
  have h' : TargetInvariant.relocateFixed A e x = TargetInvariant.relocateFixed A e y :=
    source_fixed_cut_injective (k:=k) (I:=I) (W:=W) a.val (n-a.val) h
  have u := congrArg Subtype.val h'
  rw [TargetInvariant.relocateFixed_read,TargetInvariant.relocateFixed_read] at u
  exact Subtype.ext ((InvariantCut.relocate A e).injective u)

#print axioms source_fixed_cut_injective
#print axioms source_cut_injective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorCanonicalCut
