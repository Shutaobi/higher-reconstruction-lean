import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31

/-! Conjugate a given all-degree chain map between two literal ULifts
back to the original Hom carriers. The lift and detect proofs reuse
the same original witnesses, with only ULift.down on both sides. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Chain Cochain Quasi)
open DiagonalClasses (H onH exacts cls)

universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k}
variable (f : Chain (liftCochain D) (liftCochain E))

def downChain31 : Chain D E where
  app n := (componentEquiv E n).symm.toLinearMap.comp
    ((f.app n).comp (componentEquiv D n).toLinearMap)
  comm n x :=
    congrArg (fun z : (liftCochain E).X (n+1) => z.down) (f.comm n (ULift.up x))

theorem downChain_app31 (n : ℤ) (x : D.X n) :
    (downChain31 f).app n x = (f.app n (ULift.up x)).down := rfl

theorem downChain_quasi31 (h : Quasi f) : Quasi (downChain31 f) where
  lift n y hy := by
    obtain ⟨x,hx,w,hw⟩ := h.lift n (ULift.up y) (congrArg ULift.up hy)
    exact ⟨x.down,congrArg ULift.down hx,w.down,congrArg ULift.down hw⟩
  detect n x hx := by
    rintro ⟨w,hw⟩
    obtain ⟨a,ha⟩ := h.detect n (ULift.up x) (congrArg ULift.up hx)
      ⟨ULift.up w,congrArg ULift.up hw⟩
    exact ⟨a.down,congrArg ULift.down ha⟩

theorem downChain_onH_liftGrade31 (n : ℤ) (z : H D n) :
    liftHGradeEquiv31 E n (onH (downChain31 f) n z) =
      onH f n (liftHGradeEquiv31 D n z) := by
  obtain ⟨a,rfl⟩ := (exacts D n).mkQ_surjective z
  rfl

#print axioms downChain31
#print axioms downChain_app31
#print axioms downChain_quasi31
#print axioms downChain_onH_liftGrade31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
