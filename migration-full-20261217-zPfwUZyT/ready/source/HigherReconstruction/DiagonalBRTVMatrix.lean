import HigherReconstruction.DiagonalBRTVBlocks
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    {U V X Y Z T : Probe A p}
open ConeTransport

namespace Regrade
variable (r : Regrade X U) (e : Cones.Extension U V)

def pickY (n : ℤ) (z : Ar T e.join n) : Ar T V n :=
  ⟨(LinearMap.snd _ _ _).comp z.val,fun m t h => (z.property m t h).2⟩

def pickX (n : ℤ) (z : Ar T e.join n) : Ar T X (n+1) :=
  ⟨r.g.symm.toLinearMap.comp ((LinearMap.fst _ _ _).comp z.val),by
    intro m t h
    rw [← add_assoc]
    exact r.undo _ _ (z.property m t h).1⟩

theorem evaluate (n : ℤ) (b : Ar T V n) (a : Ar T X (n+1)) (t : T.space) :
    (show Ar T e.join n from ((r.standard φ e).check T).app n (b,a)).val t =
      (r.g (a.val t),b.val t) := by
  change (0,b.val t)+(r.g (a.val t),0)=(r.g (a.val t),b.val t)
  exact Prod.ext (zero_add _) (add_zero _)

theorem bijective (T : Probe A p) (n : ℤ) :
    Function.Bijective (((r.standard φ e).check T).app n) := by
  constructor
  · rintro ⟨b,a⟩ ⟨b',a'⟩ h
    have z (t : T.space) : (r.g (a.val t),b.val t) = (r.g (a'.val t),b'.val t) :=
      (r.evaluate φ e n b a t).symm.trans ((congrArg
        (fun q : Ar T e.join n => q.val t) h).trans (r.evaluate φ e n b' a' t))
    exact Prod.ext (Subtype.ext (LinearMap.ext (fun t => congrArg Prod.snd (z t))))
      (Subtype.ext (LinearMap.ext (fun t => r.g.injective (congrArg Prod.fst (z t)))))
  · intro z
    refine ⟨(pickY e n z,r.pickX e n z),Subtype.ext (LinearMap.ext ?_)⟩
    intro t
    exact (r.evaluate φ e n _ _ t).trans (Prod.ext (r.g.apply_symm_apply _) rfl)

include r in
theorem cone : (factors p φ).dg.IsCone X V e.join :=
  ⟨r.standard φ e,fun T => strictIso _ (r.bijective φ e T)⟩

#print axioms evaluate
#print axioms bijective
#print axioms cone
end Regrade

end Slice
end HigherReconstruction.PointRecovery.Morita
end
