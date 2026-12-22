import HigherReconstruction.HR67OriginalPCNoHCohRepresentative
import HigherReconstruction.JCBridge
import HigherReconstruction.GJFunctor
import HigherReconstruction.MHLabel
import HigherReconstruction.NBScalar
import HigherReconstruction.PeifferStable

/-! The very first arrow of the literal ordinary marked path, read
on the original stable quotient. The chosen representative y in the
canonical endpoint is exactly the one passed to a subsequent Raw
path; its coefficient is read by the inverse canonical chart. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Ordinary PCDual.Joint PCDual.GZ.Jacobi
open CompletedFiltration
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]

local notation "Λ" => Module.End R (R × M)
local notation "X" => (HigherReconstruction.FiniteQuotient.Corner.data (Standard.C R M) k)
local notation "S₀" => (Canonical.start R X)
local notation "c₀" => (Canonical.presentation R X)
local notation "hc₀" => (scalar_bijective k (Standard.C R M))
local notation "f₀" => (PCDual.Joint.Coeff.firstArrow c₀ hc₀)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

theorem originalMarkedFirstArrow_noH_class (y : (whole (S₀).space.data.pc).Z 0) :
    Coh.arrow f₀ ((Handoff.label X).symm (q₀ ((c₀).E.symm y.val))) =
      Coh.classOf (S₀).adjoin (originalPCNoHCycle S₀ y) := by
  let x : Λ := (c₀).E.symm y.val
  have hx : (X).i x ∈ (Source.dg X).gr.C 0 := by
    change (X).i x ∈ Source.part X (0 : ℤ)
    rw [Source.part, if_pos le_rfl]
    exact (X).i_mem x
  let z : Coh.Z (Source.dg X) := Coh.cycle (Source.dg X) ((X).i x) hx
  have hlabel : Handoff.label X (Coh.classOf (Source.dg X) z) = q₀ x :=
    (Handoff.label_mk X z).trans (PeifferBar.Adjoined.aug_coeff X x)
  let g : Compatible (f₀).toMap.chain (whole (Source.dg X).gr) (whole (S₀).adjoin.gr) :=
    wholeMap (f₀).toMap.chain
  have hcycle : g.cycles 0 z = originalPCNoHCycle S₀ y := by
    apply Subtype.ext
    apply Subtype.ext
    change ((f₀).alg ((X).i x)).val = (originalPCNoHCycle S₀ y).val.val
    calc
      _ = ((c₀).inj x).val :=
        congrArg (fun v : (S₀).adjoin.T => v.val) ((c₀).first_on_coeff hc₀ x)
      _ = (S₀).data.pointed.base.f ((c₀).E x) := (c₀).inj_val x
      _ = (S₀).data.pointed.base.f y.val :=
        congrArg ((S₀).data.pointed.base.f) ((c₀).E.apply_symm_apply y.val)
      _ = _ := (originalPCNoHCycle_val S₀ y).symm
  have hclass :
      Coh.arrow f₀ (Coh.classOf (Source.dg X) z) =
        Coh.classOf (S₀).adjoin (originalPCNoHCycle S₀ y) := by
    change g.onH 0 (Submodule.Quotient.mk z) = _
    exact (g.onH_mk 0 z).trans (congrArg (Coh.classOf (S₀).adjoin) hcycle)
  have hsource : (Handoff.label X).symm (q₀ x) = Coh.classOf (Source.dg X) z :=
    (congrArg (Handoff.label X).symm hlabel.symm).trans
      ((Handoff.label X).symm_apply_apply (Coh.classOf (Source.dg X) z))
  exact (congrArg (Coh.arrow f₀) hsource).trans hclass

#print axioms originalMarkedFirstArrow_noH_class
end HigherReconstruction.FiniteQuotient.Recognition
end
