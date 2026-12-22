import HigherReconstruction.PeifferContactRead
import HigherReconstruction.PeifferOrdEnhanced
import HigherReconstruction.PeifferIsolatedCriterion

/-! # §5.3 fixed-φ threefold criterion through the actual supported point
The reverse implication uses the *marked* zigzag. It does not purport to
recover a marked zigzag from a bare isomorphism of base rings. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive PeifferLinear PeifferBridge TwoTerm Periodic
open ResidueDual Series FiniteQuotient FiniteQuotient.Standard
universe u
open ResidueDual.Node.Chart
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite neActual
variable {k : Type u} [Field k] [CharZero k] {R S : Type u}
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [IsNoetherianRing R] [IsLocalRing R]
  [IsNoetherianRing S] [IsLocalRing S]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
  [IsDomain R] [IsDomain S]
  {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module R G] [Module S H]
  [IsScalarTower k R G] [IsScalarTower k S H]
  [Module.Finite R G] [Module.Finite S H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner R G)] [IsEmpty (Corner S H)]

set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6500
variable {I J : Type u} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)


variable (φ : (C R G).A k ≃ₐ[k] (C S H).A k) (B : Locus R G) (D : Locus S H)
  {s : (balanced ((C R G).data k)).Choice} {r : (balanced ((C S H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator (target_residue E.coords)).chart
    (Standard.cech k B.generator (target_residue E.coords)) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator (target_residue F.coords)).chart
    (Standard.cech k D.generator (target_residue F.coords)) (pull (actual k) (Kernel.actions r)))

variable (a : OrdinaryNCCR ((C R G).data k) R) (b : OrdinaryNCCR ((C S H).data k) S)
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a.transfer.M a.transfer.m)
  {K : Cat.Perfect.{u,u+1} k} (x : Geometric K a) (y : Geometric K b)
  {ρ : Cat.Rep k R x.sg.O} {ρ' : Cat.Rep k S y.sg.O}
  (g : ρ.Geometry x.sg.G (x.Γ (R ⧸ IsLocalRing.maximalIdeal R)))
  (g' : ρ'.Geometry y.sg.G (y.Γ (S ⧸ IsLocalRing.maximalIdeal S)))
  {P : PointRecovery.Morita.Hoch.Panels.{u,u,u+1} k}
  (x₁ : Cat.SplitFrame P (E.split M) x.sg (x.Γ (R ⧸ IsLocalRing.maximalIdeal R)))
  (x₂ : Cat.SplitFrame P (F.split M) y.sg (y.Γ (S ⧸ IsLocalRing.maximalIdeal S)))
  (u₁ : (balanced ((C R G).data k)).Choice)
  (u₂ : (balanced ((C S H).data k)).Choice)

include roots cos g g' x₁ x₂ in
theorem read_fixed :
    EqualCyclic ((C R G).data k) ((C S H).data k) φ
      (Standard.target k B.generator (target_residue E.coords))
      (Standard.target k D.generator (target_residue F.coords))
      (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ ↔
    fullOver ((C R G).data k) ((C S H).data k) φ ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.sg (x.Γ (R ⧸ IsLocalRing.maximalIdeal R)))
        (Cat.closedWorld y.sg (y.Γ (S ⧸ IsLocalRing.maximalIdeal S)))) ∧ E.ReadPoint F M := by
  have H := fixed_phi φ B D (target_residue E.coords) (target_residue F.coords)
    p q a.inputs b.inputs roots cos u₁ u₂
  constructor
  · intro h
    have z := H.mpr h
    obtain ⟨c⟩ := x.enhanced.full_path y.enhanced z
    exact ⟨z,⟨c⟩, E.read_full F M x₁ x₂ g g' roots c⟩
  · intro h
    exact H.mp h.1

#print axioms read_fixed
end HigherReconstruction.PeifferBar.Adjoined

