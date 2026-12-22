import HigherReconstruction.NBCommon
import HigherReconstruction.NBScalar

/-!
# The one-vertex model is a consequence of the Keller–Van den Bergh presentation and the raw list
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical

open PCDual PCDual.Unbounded PCDual.Ordinary PCDual.Joint PCDual.Handoff
open PCDual.GZ PCDual.GZ.Jacobi CompletedQuotient
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)

variable {k T M : Type} [Field k] [CommRing T] [Algebra k T]
  [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M]
  [IsNoetherianRing T] [IsLocalRing T] [Module.Finite T M]
  [IsAdicComplete (maximalIdeal T) T]

set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000

def residueFinite (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    FiniteDimensional k (T ⧸ maximalIdeal T) :=
  Module.Finite.of_surjective (Algebra.linearMap k (T ⧸ maximalIdeal T)) res

def FullPresentation (M : Type) [AddCommGroup M] [Module T M] [Module k M]
    [IsScalarTower k T M] [Module.Finite T M]
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) : Prop :=
  letI := residueFinite res
  ∃ (I J : Type) (_ : Fintype J) (q : GradedQuiver I J) (e : I) (W : Moser.Series k J)
      (A : PC k),
    Nonempty (Raw.Zigzag (Raw.forget (Canonical.start T ((C T M).data k))) (Raw.forget A)) ∧
    Nonempty (Presentation q e A W)

theorem model_from_full [CharZero k] (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (P : FullPresentation M res) (h : Single.Listed k ((C T M).A k)) :
    Extension.Model (Source.dg ((C T M).data k)) := by
  letI := residueFinite res
  obtain ⟨I,J,fin,q,e,W,A,⟨z⟩,⟨p⟩⟩ := P
  letI := fin
  obtain ⟨L,fl,u,hu,⟨a⟩⟩ := Single.listed_reference ch nul h
  letI := fl
  letI := jac_local hu.1
  exact Extension.model_of_local T ((C T M).data k) (scalar_bijective k (C T M)) z p
    ((label ((C T M).data k)).trans a)

#print axioms residueFinite
#print axioms model_from_full
end HigherReconstruction.FiniteQuotient.Recognition
