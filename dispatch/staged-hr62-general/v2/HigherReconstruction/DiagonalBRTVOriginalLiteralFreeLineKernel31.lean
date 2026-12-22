import HigherReconstruction.DiagonalBRTVLiteralFreeLineComposite31
import HigherReconstruction.DiagonalBRTVLiteralZeroCokerBoundary31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerHZero31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31
import HigherReconstruction.DiagonalBRTVLiteralFreeLineCoker31

/-! If the actual ordinary cokernel arrow factors through the actual R,
its original literal degree-zero matrix is a dg boundary. The proof uses
lifts into and out of the true free-line factor, not a zero-object axiom. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev originalLiteralFreeLineTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => originalLiteralFreeLineTable31 F

theorem originalLiteralZeroCoker_boundary31
    (x : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun p : P k I => F*p))
    (hx : s.onLiteralClosedCoker31 x = 0) :
    ∃ h : ((ℒ).hom Q T).X (-1), ((ℒ).hom Q T).d (-1) h = x.val := by
  apply Z2.literalZeroCoker_boundary31 (algebraMap k (P k I)) x hnz
  apply LinearMap.ext
  intro z
  exact congrArg (fun g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M => g z) hx

theorem originalLiteralCoker_factorFreeLine_boundary31
    (x : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun p : P k I => F*p))
    (a : (s.entryCok Q.down).M →ₗ[R] R) (b : R →ₗ[R] (s.entryCok T.down).M)
    (hx : s.onLiteralClosedCoker31 x = b.comp a) :
    ∃ h : ((ℒ).hom Q T).X (-1), ((ℒ).hom Q T).d (-1) h = x.val := by
  let i := freeLineEntryIso31 s
  obtain ⟨y,hy⟩ := originalLiteralCoker_lift31 s hnz (i.symm.toLinearMap.comp a)
  obtain ⟨z,hz⟩ := originalLiteralCoker_lift31 s hnz (b.comp i.toLinearMap)
  let c : (ℒ).ZMap Q T 0 := (ℒ).zcomp (zero_add (0:ℤ)) z y
  have hc : s.onLiteralClosedCoker31 c = b.comp a := by
    change s.onLiteralClosedCoker31 ((ℒ).zcomp (zero_add (0:ℤ)) z y) = b.comp a
    rw [onLiteralClosedCoker_comp31,hy,hz]
    apply LinearMap.ext
    intro v
    exact congrArg b (i.apply_symm_apply (a v))
  have hd : s.onLiteralClosedCoker31 (x-c)=0 := by
    rw [onLiteralClosedCoker_sub31,hx,hc,sub_self]
  obtain ⟨h₁,hh₁⟩ := originalLiteralZeroCoker_boundary31 s (x-c) hnz hd
  let h₂ := Z2.freeLineCompositeHomotopy31 (algebraMap k (P k I)) y z
  have hh₂ : ((ℒ).hom Q T).d (-1) h₂ = c.val :=
    Z2.freeLineComposite_boundary31 (algebraMap k (P k I)) y z
  refine ⟨h₁+h₂,?_⟩
  rw [map_add,hh₁,hh₂]
  exact sub_add_cancel _ _

#print axioms originalLiteralZeroCoker_boundary31
#print axioms originalLiteralCoker_factorFreeLine_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
