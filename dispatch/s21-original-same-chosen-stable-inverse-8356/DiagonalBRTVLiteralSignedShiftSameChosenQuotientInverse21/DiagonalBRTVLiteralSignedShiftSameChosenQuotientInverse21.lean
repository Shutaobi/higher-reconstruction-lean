import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21
import HigherReconstruction.DiagonalBRTVFiniteProjectiveFactorStableClassRead21

/-! Read the two suspension defects for the already chosen α, β, t and t'.
The original signed quotient is q, and the other projection is the very
Slice.p of the given top row. This leaves the third-point p-squares on
those same α and β intact and makes no second choice of comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
  (mkQ_eq_of_finiteProjectiveFactor21)

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_sameChosenQuotientDefects21
    (J' S' : Coh R)
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (t : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R]
        (s.literalShiftFreeCoh31 Q.down).M)
    (t' : S'.M →ₗ[R] J'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z))
    (hβ : ∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z))
    (ht : ∀ z, t (literalSignedShiftQuotientR21 s Q.down z) = v₀ (u₀ z) - z)
    (ht' : ∀ z, t' (top.p z) = u₀ (v₀ z) - z) :
    β.comp α - LinearMap.id = (literalSignedShiftQuotientR21 s Q.down).comp t ∧
      α.comp β - LinearMap.id = top.p.comp t' := by
  let q := literalSignedShiftQuotientR21 s Q.down
  have hq : Function.Surjective q := literalSignedShiftQuotientR_surjective21 s Q.down
  constructor
  · refine LinearMap.ext ?_
    intro y
    obtain ⟨z,rfl⟩ := hq y
    have h₁ : α (q z) = top.p (u₀ z) := hα z
    have h₂ : β (top.p (u₀ z)) = q (v₀ (u₀ z)) := hβ (u₀ z)
    have h₃ : t (q z) = v₀ (u₀ z) - z := ht z
    change β (α (q z)) - q z = q (t (q z))
    calc
      _ = q (v₀ (u₀ z)) - q z := by rw [h₁,h₂]
      _ = q (v₀ (u₀ z) - z) := (map_sub q _ _).symm
      _ = _ := congrArg (fun x => q x) h₃.symm
  · refine LinearMap.ext ?_
    intro y
    obtain ⟨z,rfl⟩ := top.onto y
    have h₁ : β (top.p z) = q (v₀ z) := hβ z
    have h₂ : α (q (v₀ z)) = top.p (u₀ (v₀ z)) := hα (v₀ z)
    change α (β (top.p z)) - top.p z = top.p (t' (top.p z))
    calc
      _ = top.p (u₀ (v₀ z)) - top.p z := by rw [h₁,h₂]
      _ = top.p (u₀ (v₀ z) - z) := (map_sub top.p _ _).symm
      _ = _ := congrArg (fun x => top.p x) (ht' z).symm

theorem literalSignedShift_sameChosenQuotientsStableInverse21
    (J' S' : Coh R) [Module.Projective R J'.M]
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (t : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R]
        (s.literalShiftFreeCoh31 Q.down).M)
    (t' : S'.M →ₗ[R] J'.M)
    (hα : ∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z))
    (hβ : ∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z))
    (ht : ∀ z, t (literalSignedShiftQuotientR21 s Q.down z) = v₀ (u₀ z) - z)
    (ht' : ∀ z, t' (top.p z) = u₀ (v₀ z) - z) :
    (sNulls R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M).mkQ (β.comp α) =
      (sNulls R (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M
        (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M).mkQ LinearMap.id ∧
    (sNulls R S'.M S'.M).mkQ (α.comp β) = (sNulls R S'.M S'.M).mkQ LinearMap.id := by
  have h := literalSignedShift_sameChosenQuotientDefects21 s Q J' S' top u₀ v₀ α β t t' hα hβ ht ht'
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M :=
    literalShiftFreeCoh_projective21 s Q.down
  exact ⟨mkQ_eq_of_finiteProjectiveFactor21 (β.comp α) LinearMap.id t
      (literalSignedShiftQuotientR21 s Q.down) h.1,
    mkQ_eq_of_finiteProjectiveFactor21 (α.comp β) LinearMap.id t' top.p h.2⟩

#print axioms literalSignedShift_sameChosenQuotientDefects21
#print axioms literalSignedShift_sameChosenQuotientsStableInverse21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
