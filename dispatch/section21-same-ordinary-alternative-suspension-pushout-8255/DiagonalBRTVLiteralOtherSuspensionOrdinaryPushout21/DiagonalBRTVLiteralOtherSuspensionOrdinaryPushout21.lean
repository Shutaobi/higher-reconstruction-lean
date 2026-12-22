import HigherReconstruction.DiagonalBRTVExactRowsJointMap21
import HigherReconstruction.DiagonalBRTVEntryCok

/-! Ordinary pushout UMP for the actual other pair of exact
rows. Construct the desc by the verified joint map's kernel,
not from a premise that the diagram is already a pushout. -/
noncomputable section
universe u
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

variable {R A B J W S X : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup W] [Module R W]
  [AddCommGroup S] [Module R S] [AddCommGroup X] [Module R X]

theorem ordinaryPushoutOfExactRows21
    (top : Slice R A J S) (bot : Slice R B W S)
    (g : A →ₗ[R] B) (b : J →ₗ[R] W)
    (hl : ∀ x, bot.i (g x) = b (top.i x)) (hr : ∀ z, bot.p (b z) = top.p z)
    (c : B →ₗ[R] X) (d : J →ₗ[R] X) (hs : ∀ x, c (g x) = d (top.i x)) :
    ∃! m : W →ₗ[R] X, (∀ y, m (bot.i y) = c y) ∧ (∀ z, m (b z) = d z) := by
  let φ := exactRowsJointMap21 bot.i b
  let ψ := exactRowsJointMap21 c d
  have ho : Function.Surjective φ := exactRowsJointMap_surjective21 top bot b hr
  have hk : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro z hz
    change φ z = 0 at hz
    obtain ⟨a,ha⟩ := (exactRowsJointMap_eqZero21 top bot g b hl hr z).mp hz
    change ψ z = 0
    rw [ha]
    change c (- g a) + d (top.i a) = 0
    rw [map_neg,hs a,neg_add_cancel]
  let e := φ.quotKerEquivOfSurjective ho
  let qlift := (LinearMap.ker φ).liftQ ψ hk
  let m : W →ₗ[R] X := qlift.comp e.symm.toLinearMap
  have hm (z : B × J) : m (φ z) = ψ z := by
    have he : e.symm (φ z) = Submodule.Quotient.mk z := e.symm_apply_eq.mpr rfl
    change qlift (e.symm (φ z)) = ψ z
    calc
      _ = qlift (Submodule.Quotient.mk z) := congrArg (fun x => qlift x) he
      _ = _ := rfl
  have hi (y : B) : m (bot.i y) = c y := by
    have h : m (bot.i y + b 0) = c y + d 0 := hm (y,0)
    simpa only [map_zero,add_zero] using h
  have hb (z : J) : m (b z) = d z := by
    have h : m (bot.i 0 + b z) = c 0 + d z := hm (0,z)
    simpa only [map_zero,zero_add] using h
  refine ⟨m,⟨hi,hb⟩,?_⟩
  intro n hn
  apply LinearMap.ext
  intro w
  obtain ⟨⟨y,z⟩,rfl⟩ := ho w
  change n (bot.i y + b z) = m (bot.i y + b z)
  calc
    _ = c y + d z := by rw [map_add,hn.1 y,hn.2 z]
    _ = _ := by rw [map_add,hi y,hb z]

#print axioms ordinaryPushoutOfExactRows21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOtherSuspension_ordinaryPushoutR21
    (J' W S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (bot : Slice R (s.entryCok T.down).M W.M S'.M)
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
    (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
    {X : Type u} [AddCommGroup X] [Module R X]
    (c : (s.entryCok T.down).M →ₗ[R] X) (d : J'.M →ₗ[R] X)
    (hs : ∀ x, c (g x) = d (top.i x)) :
    ∃! m : W.M →ₗ[R] X, (∀ y, m (bot.i y) = c y) ∧ (∀ z, m (b' z) = d z) :=
  Slice.ordinaryPushoutOfExactRows21 top bot g b' hl hr c d hs

#print axioms literalOtherSuspension_ordinaryPushoutR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
