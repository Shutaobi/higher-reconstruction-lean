import HigherReconstruction.MHDeduce
import HigherReconstruction.NBCommon
import HigherReconstruction.NBRoot

/-!
# The smooth single-curve argument, with separate inputs in the two branches
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open FiniteQuotient.Recognition
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open ResidueDual Series FiniteQuotient FiniteQuotient.Standard
universe v
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type} [Field k] {R S : ℕ → Type}
  [∀ n, CommRing (R n)] [∀ n, CommRing (S n)]
  [∀ n, Algebra k (R n)] [∀ n, Algebra k (S n)]
  [IsNoetherianRing (R 0)] [IsLocalRing (R 0)]
  [IsNoetherianRing (S 0)] [IsLocalRing (S 0)]
  [IsAdicComplete (IsLocalRing.maximalIdeal (R 0)) (R 0)] [IsAdicComplete (IsLocalRing.maximalIdeal (S 0)) (S 0)]
  [IsDomain (R 0)] [IsDomain (S 0)]
  {G H : Type} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module (R 0) G] [Module (S 0) H]
  [IsScalarTower k (R 0) G] [IsScalarTower k (S 0) H]
  [Module.Finite (R 0) G] [Module.Finite (S 0) H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner (R 0) G)] [IsEmpty (Corner (S 0) H)]

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
variable (φ : (C (R 0) G).A k ≃ₐ[k] (C (S 0) H).A k)
  (resT : Function.Surjective (algebraMap k ((R 0) ⧸ IsLocalRing.maximalIdeal (R 0))))
  (resU : Function.Surjective (algebraMap k ((S 0) ⧸ IsLocalRing.maximalIdeal (S 0))))
  {s : (balanced ((C (R 0) G).data k)).Choice} {r : (balanced ((C (S 0) H).data k)).Choice}
  (p : ∀ h : FreeOff G {IsLocalRing.maximalIdeal (R 0)}, ResidueDual.Chart.Duality (Standard.source k (isolated h).generator resT).chart
    (Standard.cech k (isolated h).generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ∀ l : FreeOff H {IsLocalRing.maximalIdeal (S 0)}, ResidueDual.Chart.Duality (Standard.source k (isolated l).generator resU).chart
    (Standard.cech k (isolated l).generator resU) (pull (actual k) (Kernel.actions r)))

variable (a : Inputs ((C (R 0) G).data k) (R 0)) (b : Inputs ((C (S 0) H).data k) (S 0))
  (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

variable {K : Cat.Perfect.{0,v} k} (x : Enhanced K a) (y : Enhanced K b)
  {κ : x.sg.O} {κ' : y.sg.O}
  {ρ : Cat.Rep k (R 0) x.sg.O} {ρ' : Cat.Rep k (S 0) y.sg.O}
  (g : ρ.Geometry x.sg.G κ) (g' : ρ'.Geometry y.sg.G κ')
  {α β : Spine.Split} (two : Cat.DG.SectionTwo R S α β x.sg.B y.sg.B κ κ')
  (d : α.dim = 3) (d' : β.dim = 3)


variable [CharZero k]

include φ p q cos g g' two d d' in
theorem reconstruction_one
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (gM : FreeOnRegular (R 0) G) (gN : FreeOnRegular (S 0) H)
    (brown : ¬ Isolated (R 0) → Single.Listed k (Stable (R 0) G))
    (m : ¬ Isolated (R 0) → Extension.Model (Source.dg ((C (R 0) G).data k)))
    (n : ¬ Isolated (S 0) → Extension.Model (Source.dg ((C (S 0) H).data k))) :
    (Isolated (R 0) ↔ Isolated (S 0)) ∧
    (∃ ψ : (C (R 0) G).A k ≃ₐ[k] (C (S 0) H).A k,
      fullOver ((C (R 0) G).data k) ((C (S 0) H).data k) ψ ∧ (Isolated (R 0) → ψ = φ)) ∧
    Nonempty (Cat.Path x.sg y.sg) ∧ Nonempty (R 0 ≃ₐ[k] S 0) := by
  have same := common_locus φ x.resolution y.resolution gM gN resT resU
  refine ⟨same,?_⟩
  by_cases iso : Isolated (R 0)
  · have h : FreeOff G {IsLocalRing.maximalIdeal (R 0)} := fun P _ hp => gM P (iso P hp)
    have l : FreeOff H {IsLocalRing.maximalIdeal (S 0)} := fun P _ hp => gN P (same.mp iso P hp)
    obtain ⟨z,c,e⟩ := reconstruction_isolated φ h l resT resU (p h) (q l) a b
      (rootCondition nul) cos x y g g' two d d'
    exact ⟨⟨φ,z,fun _ => rfl⟩,c,e⟩
  · have listed := listed_change (actual k) (brown iso)
    obtain ⟨⟨z,hz⟩,c,e⟩ := reconstruction_listed φ resT resU a b x y g g' two d d'
      ch nul listed (m iso) (n (mt same.mpr iso))
    exact ⟨⟨_,hz,fun h => (iso h).elim⟩,c,e⟩

#print axioms reconstruction_one
end HigherReconstruction.PeifferBar.Adjoined
