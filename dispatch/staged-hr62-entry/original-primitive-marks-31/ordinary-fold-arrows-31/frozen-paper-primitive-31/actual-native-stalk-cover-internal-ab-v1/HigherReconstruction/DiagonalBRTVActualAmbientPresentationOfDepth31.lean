import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import HigherReconstruction.FEResult
import HigherReconstruction.FKVariable

/-! The native cover does not need to assume an ambient presentation as
part of the named density theorem. The original internal depth/AB
proof yields an actual presentation for this same π-restriction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

omit [Fintype I] in
theorem ambientPresentationOfZero31 (C : Coh R) (hz : Subsingleton C.M) :
    Nonempty (s.AmbientPresentationOfCoh31 C) := by
  letI : Module (P k I) C.M := Module.compHom C.M s.π.toRingHom
  let Z := Fin 0 → P k I
  refine ⟨{
    E := Z, O := Z
    d₁ := 0, augment := 0
    injective := fun _ _ _ => Subsingleton.elim _ _
    surjective := fun x => ⟨0, hz.elim _ _⟩
    exactAtE := ?_
    killed := fun x => hz.elim _ _ }⟩
  ext x
  change (0 : C.M) = 0 ↔ ∃ y : Z, (0 : Z) = x
  exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩

theorem ambientPresentationOfDepth31 [IsLocalRing R] (a : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d + 1) (C : Coh R)
    (hm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast R C.M d) :
    Nonempty (s.AmbientPresentationOfCoh31 C) := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  letI : Module (P k I) C.M := Module.compHom C.M s.π.toRingHom
  letI : IsScalarTower (P k I) R C.M :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsLocalRing (P k I) := a.localRing
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  letI : IsDomain (P k I) := NoZeroDivisors.to_isDomain _
  let h : FiniteQuotient.Recognition.Periodic.Hyp (P k I) R := {
    w := F
    reg := a.nonzerodivisor
    onto := s.onto
    zero := by
      intro x
      change s.π x = 0 ↔ ∃ y, F*y=x
      rw [s.eq_zero, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩, fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩ }
  have hp : FiniteQuotient.Recognition.Periodic.Depth.Parameters (P k I) (d+1) := by
    simpa only [hcard] using (FiniteQuotient.Recognition.Periodic.Series.ambient k I)
  obtain ⟨m,n,⟨T⟩⟩ := FiniteQuotient.Recognition.Periodic.mcm_presentation h hp hm
  refine ⟨{
    E := Fin n → P k I, O := Fin m → P k I
    d₁ := T.i, augment := T.p
    injective := T.inj, surjective := T.onto
    exactAtE := ?_
    killed := ?_ }⟩
  · ext x
    exact T.exactness x
  · intro x
    change (s.π F) • x = 0
    rw [s.kill,zero_smul]

#print axioms ambientPresentationOfZero31
#print axioms ambientPresentationOfDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
