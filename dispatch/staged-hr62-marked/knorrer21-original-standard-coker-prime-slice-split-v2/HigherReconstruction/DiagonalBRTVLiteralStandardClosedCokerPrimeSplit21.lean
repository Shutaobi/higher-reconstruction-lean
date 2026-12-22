import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPrimeSlice21
import HigherReconstruction.FGSplit
import HigherReconstruction.FCBase

/-! Split the *actual localized* original closed-cone row when
its specified positive Coker target is free. In particular the
returned maps retract the original Test i and split its original
positive Coker projection, not projections of a substitute cone.
No double-suspension, support order or geometric triangle is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (p : Ideal R) [p.IsPrime] {Q T : Z2.Label F}
private abbrev literalCokerPrimeSplitTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
private abbrev literalCokerPrimeSplitModule21 (B : Factor (P k I) F) : Type u :=
  LocalizedModule p.primeCompl (s.entryCok B).M
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalCokerPrimeSplitTable21 F
local notation "Rₚ" => Localization p.primeCompl
local notation "Cₚ" => literalCokerPrimeSplitModule21 s p
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedCoker_splitAtPrime21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x))
    (hSusp : Module.Free Rₚ (Cₚ (Factor.literalSuspendFactor31 Q.down))) :
    Nonempty (Cₚ (literalStandardConeOfClosed21 φ₀ a).down ≃ₗ[Rₚ]
      (Cₚ T.down × Cₚ (Factor.literalSuspendFactor31 Q.down))) := by
  letI := hSusp
  exact (literalStandardClosedCokerPrimeSlice21 s p a hnz).split

theorem literalStandardClosedCoker_splitArrowsAtPrime21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x))
    (hSusp : Module.Free Rₚ (Cₚ (Factor.literalSuspendFactor31 Q.down))) :
    ∃ (r : Cₚ (literalStandardConeOfClosed21 φ₀ a).down →ₗ[Rₚ] Cₚ T.down)
      (t : Cₚ (Factor.literalSuspendFactor31 Q.down) →ₗ[Rₚ] Cₚ (literalStandardConeOfClosed21 φ₀ a).down),
      Function.LeftInverse r
        (LocalizedModule.map p.primeCompl (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ a).i)) ∧
      Function.RightInverse t
        (LocalizedModule.map p.primeCompl (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a))) := by
  letI := hSusp
  let e := literalStandardClosedCokerPrimeSlice21 s p a hnz
  obtain ⟨r,hr⟩ := e.retract_proj
  obtain ⟨t,ht⟩ := Module.projective_lifting_property e.p LinearMap.id e.onto
  exact ⟨r,t,hr,fun x => LinearMap.congr_fun ht x⟩

theorem literalStandardClosedCoker_freeAtPrime_of_ends21 (a : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun x : P k I => F*x))
    (hT : Module.Free Rₚ (Cₚ T.down))
    (hSusp : Module.Free Rₚ (Cₚ (Factor.literalSuspendFactor31 Q.down))) :
    Module.Free Rₚ (Cₚ (literalStandardConeOfClosed21 φ₀ a).down) := by
  letI := hT
  letI := hSusp
  obtain ⟨e⟩ := literalStandardClosedCoker_splitAtPrime21 s p a hnz hSusp
  exact Module.Free.of_equiv e.symm

#print axioms literalStandardClosedCoker_splitAtPrime21
#print axioms literalStandardClosedCoker_splitArrowsAtPrime21
#print axioms literalStandardClosedCoker_freeAtPrime_of_ends21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
