import Mathlib.Algebra.Module.ULift
import HigherReconstruction.DiagonalSignedCoordinates
import HigherReconstruction.PaperJoins.Sec025NativeMulticolourWalkCurryToOrdinary

/-! The signed ordinary classes at an actual framed one-object dg algebra.
This constructs the endpoint; it does not assert that an arbitrary panel uses it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open Table.Walk PointRecovery.Morita.Hoch
open Table.Walk.AmbientOrdinary25
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
local notation "B" => (Table.single U)
set_option maxHeartbeats 850000
set_option maxRecDepth 5200

/-- The very bar of N, placed in the listener universe of Panels.small. -/
def originalSoloBarModel25 : Hoch.Model.{u,max u v,0,(max u v)+1} B where
  groups := {
    X := fun p => ULift.{(max u v)+1} (D.bar.HH p)
    add := fun _ => inferInstance
    mod := fun _ => inferInstance
    one := ⟨D.bar.cls (-1) (MonoObject.identityAt N)⟩
    bracket p q x y := ⟨D.bar.bracket p q x.down y.down⟩ }
  cls c := ⟨D.bar.cls (-1) (MonoObject.symbolAt N c)⟩
  onto := by
    rintro ⟨x⟩
    obtain ⟨z,hz⟩ := D.bar.cls_surjective (-1) x
    refine ⟨zeroDown (toWalk N z),?_⟩
    exact congrArg ULift.up ((congrArg (D.bar.cls (-1)) (all_symbols N z)).trans hz)
  exactness c d := ⟨fun h => (exact_symbol N c d).mp (congrArg ULift.down h),
    fun h => congrArg ULift.up ((exact_symbol N c d).mpr h)⟩

private theorem toBar_from_values25 {p : ℤ} (c : Walk.Cycle B (p+1)) (z : D.bar.cycles p)
    (hz : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+1)=n),
      c.terms w h = (toWalk N z).terms w h) : toBar N c = z := by
  have hc : c = toWalk N z := by
    apply HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.ext
    funext x y n w h
    exact hz w h
  exact (congrArg (fun a => toBar N (p:=p) a) hc).trans ((cycles N p).right_inv z)

/-- This Graded is made from the original quotient and the original representatives. -/
def originalSoloBarGraded25 : Graded (originalSoloBarModel25 N) where
  classOf p c := ⟨D.bar.cls p (toBar N c)⟩
  zero c := congrArg (fun z : D.bar.cycles (-1) => ULift.up (D.bar.cls (-1) z)) (same_symbol N c)
  unit := rfl
  onto p := by
    rintro ⟨x⟩
    obtain ⟨z,hz⟩ := D.bar.cls_surjective p x
    exact ⟨toWalk N z,congrArg ULift.up ((congrArg (D.bar.cls p) ((cycles N p).right_inv z)).trans hz)⟩
  exactness p c d := ⟨fun h => (quotient_iff N c d).mp (congrArg ULift.down h),
    fun h => congrArg ULift.up ((quotient_iff N c d).mpr h)⟩
  add p c d e he := by
    apply ULift.ext
    change D.bar.cls p (toBar N e) = D.bar.cls p (toBar N c) + D.bar.cls p (toBar N d)
    rw [← map_add]
    apply congrArg (D.bar.cls p)
    apply toBar_from_values25 N
    intro x y n w h
    rw [walk_add N _ _ w h,show toWalk N (toBar N c) = c from (cycles N p).left_inv c,
      show toWalk N (toBar N d) = d from (cycles N p).left_inv d]
    exact he w h
  smul p a c d hd := by
    apply ULift.ext
    change D.bar.cls p (toBar N d) = a • D.bar.cls p (toBar N c)
    rw [← map_smul]
    apply congrArg (D.bar.cls p)
    apply toBar_from_values25 N
    intro x y n w h
    rw [walk_smul N a _ w h,show toWalk N (toBar N c) = c from (cycles N p).left_inv c]
    exact hd w h

theorem originalSoloBarGerstenhaber25 : (originalSoloBarGraded25 N).Gerstenhaber := by
  intro p q c d e he
  apply ULift.ext
  change D.bar.cls (p+q) (toBar N e) =
    D.bar.bracket p q (D.bar.cls p (toBar N c)) (D.bar.cls q (toBar N d))
  rw [D.bar.bracket_mk]
  apply congrArg (D.bar.cls (p+q))
  apply toBar_from_values25 N
  intro x y n w h
  exact (he w h).trans (explicit_commutator N c d w h).symm

/-- Every physical class, not just HH⁰, has an ordinary product-total representative
on this very U. Its image is read using the side map on the model just constructed. -/
theorem originalSoloOrdinary_allClasses25 (p : ℤ) (z : D.bar.HH p) :
    ∃ (C : Product B (p+1)) (hC : OrdinaryClosed C),
      Graded.side N (originalSoloBarGraded25 N) p
        ((originalSoloBarGraded25 N).classOf p (ordinaryToWalkCycle C hC)) = z := by
  obtain ⟨a,ha⟩ := D.bar.cls_surjective p z
  obtain ⟨C,hC,h⟩ := actualCycle_from_ordinary25 (toWalk N a)
  refine ⟨C,hC,?_⟩
  rw [Graded.side_cls,h]
  exact (congrArg (D.bar.cls p) ((cycles N p).right_inv a)).trans ha

#print axioms originalSoloBarGraded25
#print axioms originalSoloBarGerstenhaber25
#print axioms originalSoloOrdinary_allClasses25
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
