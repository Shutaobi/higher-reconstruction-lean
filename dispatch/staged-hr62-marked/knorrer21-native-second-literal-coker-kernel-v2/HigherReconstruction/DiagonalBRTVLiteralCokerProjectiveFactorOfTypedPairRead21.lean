import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31

/-! All algebraic work for one fixed pair of original Cokers. A typed
coefficient read with its closed-representative formula and injectivity
on the actual literal Hom classes detects the finite-projective factor.
No elaboration of a singularity model or category functor is needed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F)
private abbrev literalTypedPairKernelTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalTypedPairKernelTable21 F
set_option maxRecDepth 4400

theorem literalCokerProjectiveFactor_of_typedPairRead21
    (Q T : Z2.Label F) (hnz : Function.Injective (fun z : P k I => F*z)) {H : Type u}
    (read : ((s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) → H)
    (onClass : (ℒ).Hom Q T 0 → H)
    (onRep : ∀ x : (ℒ).ZMap Q T 0, onClass (Table.degreeZero x) = read (s.onLiteralClosedCoker31 x))
    (hinj : Function.Injective onClass)
    (f g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (same : read f = read g) :
    ∃ P₀ : Coh R, Module.Projective R P₀.M ∧
      ∃ (α : (s.entryCok Q.down).M →ₗ[R] P₀.M)
        (β : P₀.M →ₗ[R] (s.entryCok T.down).M), f - g = β.comp α := by
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=T) hnz f
  obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=T) hnz g
  have hxy : Table.degreeZero x = Table.degreeZero y := hinj (by
    calc
      _ = read (s.onLiteralClosedCoker31 x) := onRep x
      _ = read f := congrArg read hx
      _ = read g := same
      _ = read (s.onLiteralClosedCoker31 y) := (congrArg read hy).symm
      _ = _ := (onRep y).symm)
  obtain ⟨P₀,hP,α,β,hαβ⟩ := (s.originalLiteralStableCoker_class_iff31 x y hnz).mp hxy
  exact ⟨P₀,hP,α,β,by simpa only [hx,hy] using hαβ⟩

#print axioms literalCokerProjectiveFactor_of_typedPairRead21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
