import HigherReconstruction.DiagonalSignedCoordinates

/-!
# An actual one-object signed graded Hochschild model

This constructs, rather than assumes, a quotiented model at the same
one-object Frame. The class is the actual signed original Walk toBar
followed by the native class map. Additivity, scalar multiplication,
unit, and bracket are read from the same original cochains.

This construction does not compare an independent canonical P₀
complex or an arbitrary externally supplied geometric model to that
native bar. It selects a native model for the existing precise Frame.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
local notation "B" => (Table.single U)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6700

private theorem auditNativeCycleExt {p : ℤ} {c d : Walk.Cycle B p}
    (h : ∀ {a b : Unit} {n : ℤ} (w : Walk B a b) (hw : w.deg+p=n),
       c.terms w hw = d.terms w hw) : c=d := by
  have E : ((@c.terms) : TermsAt B p) = (@d.terms) := by
    funext a b n w hw
    exact h w hw
  cases c
  cases d
  cases E
  rfl

def auditNativeOneObjectModel : Hoch.Model.{u,max u v,0,0} B where
  groups := MonoObject.values D (D.bar.cls (-1) (MonoObject.identityAt N))
  cls c := D.bar.cls (-1) (MonoObject.symbolAt N c)
  onto := by
    intro x
    obtain ⟨z,hz⟩ := D.bar.cls_surjective (-1) x
    refine ⟨zeroDown (toWalk N z),?_⟩
    exact (congrArg (D.bar.cls (-1)) (all_symbols N z)).trans hz
  exactness := by
    intro c d
    change D.bar.cls (-1) (MonoObject.symbolAt N c) =
      D.bar.cls (-1) (MonoObject.symbolAt N d) ↔ Walk.Cohomologous c d
    rw [← same_symbol N c,← same_symbol N d,quotient_iff N,rel_zero]

def auditNativeOneObjectGraded : Graded (auditNativeOneObjectModel N) where
  classOf p c := D.bar.cls p (toBar N c)
  zero c := congrArg (D.bar.cls (-1)) (same_symbol N c)
  unit := rfl
  onto := by
    intro p x
    obtain ⟨z,hz⟩ := D.bar.cls_surjective p x
    refine ⟨toWalk N z,?_⟩
    exact (congrArg (D.bar.cls p) ((cycles N p).right_inv z)).trans hz
  exactness p c d := quotient_iff N (p:=p) c d
  add := by
    intro p c d e he
    let z := toBar N c + toBar N d
    have hc : toWalk N (toBar N c)=c := (cycles N p).left_inv c
    have hd : toWalk N (toBar N d)=d := (cycles N p).left_inv d
    have H : toWalk N z=e := by
      apply auditNativeCycleExt
      intro a b n w hw
      exact ((walk_add N (toBar N c) (toBar N d) w hw).trans
        (congrArg₂ (·+·) (congrArg (fun c₀ : Walk.Cycle B (p+1) => c₀.terms w hw) hc)
          (congrArg (fun d₀ : Walk.Cycle B (p+1) => d₀.terms w hw) hd))).trans (he w hw).symm
    have J : toBar N e=z := (congrArg (toBar N) H).symm.trans ((cycles N p).right_inv z)
    change D.bar.cls p (toBar N e) = D.bar.cls p (toBar N c)+D.bar.cls p (toBar N d)
    rw [J]
    exact map_add (D.bar.cls p) (toBar N c) (toBar N d)
  smul := by
    intro p a c e he
    let z : D.bar.cycles p := a • toBar N c
    have hc : toWalk N (toBar N c)=c := (cycles N p).left_inv c
    have H : toWalk N z=e := by
      apply auditNativeCycleExt
      intro x y n w hw
      exact ((walk_smul N a (toBar N c) w hw).trans
        (congrArg (fun c₀ : Walk.Cycle B (p+1) => a • c₀.terms w hw) hc)).trans (he w hw).symm
    have J : toBar N e=z := (congrArg (toBar N) H).symm.trans ((cycles N p).right_inv z)
    change D.bar.cls p (toBar N e) = a • D.bar.cls p (toBar N c)
    rw [J]
    exact map_smul (D.bar.cls p) a (toBar N c)

theorem audit_native_one_object_gerstenhaber : (auditNativeOneObjectGraded N).Gerstenhaber := by
  intro p q c d e he
  let z := D.bar.chainBracket p q (toBar N c) (toBar N d)
  have H : toWalk N z=e := by
    apply auditNativeCycleExt
    intro a b n w hw
    exact (explicit_commutator N c d w hw).trans (he w hw).symm
  have J : toBar N e=z := (congrArg (toBar N) H).symm.trans ((cycles N (p+q)).right_inv z)
  change D.bar.cls (p+q) (toBar N e) =
    D.bar.bracket p q (D.bar.cls p (toBar N c)) (D.bar.cls q (toBar N d))
  rw [J]
  rw [D.bar.bracket_mk]

def auditNativeOneObjectCoordinates : MonoObject.Coordinates (auditNativeOneObjectModel N) N :=
  Graded.coordinates N (auditNativeOneObjectGraded N) (audit_native_one_object_gerstenhaber N)

#print axioms auditNativeOneObjectModel
#print axioms auditNativeOneObjectGraded
#print axioms audit_native_one_object_gerstenhaber
#print axioms auditNativeOneObjectCoordinates
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
