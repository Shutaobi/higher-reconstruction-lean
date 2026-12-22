import HigherReconstruction.DiagonalSignedCoordinates
import Mathlib.Algebra.Module.ULift

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch

universe u v r
variable {k : Type u} {A : Type v} [Field k]
  {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6200

local notation "𝒰" => (Table.single U)

/-- The ordinary representative quotient on this frame, independently of
any ambient comparison theorem. It does not make it a particular panel. -/
def audit_frame_signed_model : Hoch.Model.{u,max u v,0,r} 𝒰 where
  groups :=
    { X := fun p => ULift.{r} (D.bar.HH p)
      add := fun _ => inferInstance
      mod := fun _ => inferInstance
      one := ⟨D.bar.cls (-1) (MonoObject.identityAt N)⟩
      bracket := fun p q x y => ⟨D.bar.bracket p q x.down y.down⟩ }
  cls := fun c => ⟨D.bar.cls (-1) (MonoObject.symbolAt N c)⟩
  onto := by
    intro x
    obtain ⟨z,hz⟩ := D.bar.cls_surjective (-1) x.down
    refine ⟨zeroDown (toWalk N z),?_⟩
    apply ULift.ext
    change D.bar.cls (-1) (MonoObject.symbolAt N (zeroDown (toWalk N z))) = x.down
    rw [all_symbols N z,hz]
  exactness := by
    intro c d
    exact ⟨fun e => (exact_symbol N c d).mp (congrArg ULift.down e),
      fun e => congrArg ULift.up ((exact_symbol N c d).mpr e)⟩

def audit_frame_signed_graded : Graded (audit_frame_signed_model.{u,v,r} N) where
  classOf p c := ⟨D.bar.cls p (toBar N c)⟩
  zero c := congrArg ULift.up (congrArg (D.bar.cls (-1)) (same_symbol N c))
  unit := rfl
  onto p x := by
    obtain ⟨z,hz⟩ := D.bar.cls_surjective p x.down
    refine ⟨toWalk N z,?_⟩
    apply ULift.ext
    change D.bar.cls p (toBar N (toWalk N z)) = x.down
    have eq : toBar N (toWalk N z) = z := (cycles N p).right_inv z
    rw [eq,hz]
  exactness p c d :=
    ⟨fun e => (quotient_iff N c d).mp (congrArg ULift.down e),
      fun e => congrArg ULift.up ((quotient_iff N c d).mpr e)⟩
  add p c d e he := by
    have cc : toWalk N (toBar N c) = c := (cycles N p).left_inv c
    have cd : toWalk N (toBar N d) = d := (cycles N p).left_inv d
    have ce : toWalk N (toBar N e) = e := (cycles N p).left_inv e
    have eq : toBar N e = toBar N c + toBar N d := by
      apply (cycles N p).symm.injective
      change toWalk N (toBar N e) = toWalk N (toBar N c + toBar N d)
      rw [ce]
      apply HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.ext
      funext x y n w hw
      rw [walk_add N (toBar N c) (toBar N d) w hw,cc,cd]
      exact he w hw
    apply ULift.ext
    change D.bar.cls p (toBar N e) = D.bar.cls p (toBar N c) + D.bar.cls p (toBar N d)
    rw [eq,map_add]
  smul p a c d hd := by
    have cc : toWalk N (toBar N c) = c := (cycles N p).left_inv c
    have cd : toWalk N (toBar N d) = d := (cycles N p).left_inv d
    have eq : toBar N d = a • toBar N c := by
      apply (cycles N p).symm.injective
      change toWalk N (toBar N d) = toWalk N (a • toBar N c)
      rw [cd]
      apply HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.ext
      funext x y n w hw
      rw [walk_smul N a (toBar N c) w hw,cc]
      exact hd w hw
    apply ULift.ext
    change D.bar.cls p (toBar N d) = a • D.bar.cls p (toBar N c)
    rw [eq,map_smul]

theorem audit_frame_signed_gerstenhaber :
    (audit_frame_signed_graded.{u,v,r} N).Gerstenhaber := by
  intro p q c d e he
  let z := D.bar.chainBracket p q (toBar N c) (toBar N d)
  have hz : toWalk N z = e := by
    apply HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.ext
    funext x y n w h
    exact (explicit_commutator N c d w h).trans (he w h).symm
  have barEq : toBar N e = z := by
    rw [← hz]
    exact (cycles N (p+q)).right_inv z
  apply ULift.ext
  change D.bar.cls (p+q) (toBar N e) =
    D.bar.bracket p q (D.bar.cls p (toBar N c)) (D.bar.cls q (toBar N d))
  rw [barEq,D.bar.bracket_mk]

#print axioms audit_frame_signed_model
#print axioms audit_frame_signed_graded
#print axioms audit_frame_signed_gerstenhaber
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
