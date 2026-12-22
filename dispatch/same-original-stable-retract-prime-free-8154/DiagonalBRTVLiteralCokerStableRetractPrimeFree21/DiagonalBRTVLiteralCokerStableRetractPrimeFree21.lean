import HigherReconstruction.DiagonalBRTVLiteralGrSplitParityCoker21
import HigherReconstruction.FAPrime
import HigherReconstruction.FGSplit
import HigherReconstruction.HHPeriodLocalize
import HigherReconstruction.NBResolve

/-! Localize the exact original stable Coker retraction equation.
Its projective error is retained as the second summand of an
honest localized retraction. No thick-closure or cone is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FiniteQuotient.Recognition.Periodic

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] (p : Ideal R) [p.IsPrime]
private abbrev literalStableRetractPrimeModule21 (A : Coh R) : Type u :=
  LocalizedModule p.primeCompl A.M
local notation "Rₚ" => Localization p.primeCompl
local notation "Lₚ" => literalStableRetractPrimeModule21 p
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOriginalCokerStableRetract_freeAtPrime21 {A B : Coh R}
    (e : literalOriginalCokerStableRetract21 A B) (hB : Module.Free (Rₚ) (Lₚ B)) :
    Module.Free (Rₚ) (Lₚ A) := by
  obtain ⟨i,r,N,hN,a,b,hab⟩ := e
  let li := LocalizedModule.map p.primeCompl i
  let lr := LocalizedModule.map p.primeCompl r
  let la := LocalizedModule.map p.primeCompl a
  let lb := LocalizedModule.map p.primeCompl b
  have loc : lr.comp li - LinearMap.id = lb.comp la := by
    have t := congrArg (fun f : A.M →ₗ[R] A.M => LocalizedModule.map p.primeCompl f) hab
    simpa only [li,lr,la,lb,map_sub,_root_.HigherReconstruction.Periodic.Support.loc_comp,
      LocalizedModule.map_id] using t
  let I : Lₚ A →ₗ[Rₚ] (Lₚ B × Lₚ N) := li.prod la
  let P : (Lₚ B × Lₚ N) →ₗ[Rₚ] Lₚ A := lr.coprod (-lb)
  have hIP : P.comp I = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h : lr (li x) - x = lb (la x) := LinearMap.congr_fun loc x
    change lr (li x) + -(lb (la x)) = x
    rw [← sub_eq_add_neg]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  letI := hB
  letI : Module.Finite R N.M := N.finite
  letI : Module.Projective R N.M := hN
  letI : Module.Free R N.M := _root_.HigherReconstruction.Periodic.Support.local_free
  letI : Module.Free (Rₚ) (Lₚ N) := free_loc p.primeCompl
  letI : Module.Free (Rₚ) (Lₚ B × Lₚ N) := inferInstance
  letI : Module.Projective (Rₚ) (Lₚ A) := Module.Projective.of_split I P hIP
  letI : Module.Finite R A.M := A.finite
  letI : Module.Finite (Rₚ) (Lₚ A) :=
    FiniteQuotient.Recognition.localized_finite p.primeCompl A.M
  letI : IsLocalRing (Rₚ) := _root_.HigherReconstruction.Periodic.Support.local_at p
  exact _root_.HigherReconstruction.Periodic.Support.local_free

#print axioms literalOriginalCokerStableRetract_freeAtPrime21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
