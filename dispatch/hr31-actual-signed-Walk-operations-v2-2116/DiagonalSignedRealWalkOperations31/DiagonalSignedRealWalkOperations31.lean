import HigherReconstruction.DiagonalSignedRealWalkModel31
import HigherReconstruction.DiagonalSignedCoordinates

/-! The actual one-object graded and Gerstenhaber fields. Their
cochains, boundaries and bracket are the native signed words in
the chosen algebra, transported through the already checked frame. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v s
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
local notation "B" => (Table.single U)
open MonoObject (strictUnit)
set_option maxHeartbeats 700000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 145000

def actualSignedWalkGraded31 :
    Graded (actualSignedWalkModel31 N : Hoch.Model.{u,max u v,0,s} B) where
  classOf p c := ULift.up (D.bar.cls p (toBar N c))
  zero _ := rfl
  unit := rfl
  onto p a := by
    obtain ⟨z,hz⟩ := D.bar.cls_surjective p a.down
    refine ⟨toWalk N z,?_⟩
    apply ULift.ext
    change D.bar.cls p (toBar N (toWalk N z)) = a.down
    exact (congrArg (D.bar.cls p) ((cycles N p).right_inv z)).trans hz
  exactness p c d :=
    ⟨fun h => (quotient_iff N c d).mp (congrArg ULift.down h),
      fun h => congrArg ULift.up ((quotient_iff N c d).mpr h)⟩
  add p c d e he := by
    have hx : e = toWalk N (toBar N c + toBar N d) := by
      apply Signed.ext
      funext x y n w h
      have z := walk_add N (toBar N c) (toBar N d) w h
      have hc : toWalk N (toBar N c) = c := (cycles N p).left_inv c
      have hd : toWalk N (toBar N d) = d := (cycles N p).left_inv d
      rw [hc,hd] at z
      exact (he w h).trans z.symm
    have hy : toBar N e = toBar N c + toBar N d :=
      (congrArg (toBar N) hx).trans ((cycles N p).right_inv _)
    exact congrArg ULift.up ((congrArg (D.bar.cls p) hy).trans (map_add (D.bar.cls p) _ _))
  smul p a c d hd := by
    have hx : d = toWalk N (a • toBar N c) := by
      apply Signed.ext
      funext x y n w h
      have z := walk_smul N a (toBar N c) w h
      have hc : toWalk N (toBar N c) = c := (cycles N p).left_inv c
      rw [hc] at z
      exact (hd w h).trans z.symm
    have hy : toBar N d = a • toBar N c :=
      (congrArg (toBar N) hx).trans ((cycles N p).right_inv _)
    exact congrArg ULift.up ((congrArg (D.bar.cls p) hy).trans (map_smul (D.bar.cls p) _ _))

theorem actualSignedWalkGerstenhaber31 :
    (actualSignedWalkGraded31 N : Graded (actualSignedWalkModel31 N :
      Hoch.Model.{u,max u v,0,s} B)).Gerstenhaber := by
  intro p q c d e he
  let z := D.bar.chainBracket p q (toBar N c) (toBar N d)
  have hf : e = toWalk N z := by
    apply Signed.ext
    funext x y n w h
    exact (he w h).trans (explicit_commutator N c d w h).symm
  have hz : toBar N e = z :=
    (congrArg (toBar N) hf).trans ((cycles N (p+q)).right_inv z)
  exact congrArg ULift.up ((congrArg (D.bar.cls (p+q)) hz).trans
    (D.bar.bracket_mk (toBar N c) (toBar N d)).symm)

#print axioms actualSignedWalkGraded31
#print axioms actualSignedWalkGerstenhaber31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
