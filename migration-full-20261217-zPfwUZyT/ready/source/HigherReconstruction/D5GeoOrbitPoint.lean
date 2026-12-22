import HigherReconstruction.D5GeoOrbitFixed
import HigherReconstruction.PeifferContactNCCR

/-! Transport through the same h-adjoined algebras as in the fixed-φ
theorem. We record both the actual marked zigzag and the two enhanced
paths. No residual contact hypothesis enters this implication. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open PeifferBar PeifferBar.Adjoined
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


variable (B : Locus R G) (D : Locus S H)
  {s : (balanced ((C R G).data k)).Choice} {r : (balanced ((C S H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator (target_residue E.coords)).chart
    (Standard.cech k B.generator (target_residue E.coords)) (ResidueDual.pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator (target_residue F.coords)).chart
    (Standard.cech k D.generator (target_residue F.coords)) (ResidueDual.pull (actual k) (Kernel.actions r)))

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
  {A : Type u} [Ring A] [Algebra k A] (J' : Pack k A)
  (α : (C R G).A k ≃ₐ[k] A) (δ : (C S H).A k ≃ₐ[k] A) (β : A ≃ₐ[k] A)


include roots cos g g' x₁ x₂ in
theorem point :
    J'.chart.phiStar J'.chart β 3 ''
       marked ((C R G).data k) (Standard.target k B.generator (target_residue E.coords))
         (p.relabel (actual k)) u₁ J' α =
       marked ((C S H).data k) (Standard.target k D.generator (target_residue F.coords))
         (q.relabel (actual k)) u₂ J' δ ↔
    (∃ z : COS.Zigzag (full ((C R G).data k)) (full ((C S H).data k)),
      ∀ v, δ (fullH0 ((C S H).data k) (z.equiv 0 v)) = β (α (fullH0 ((C R G).data k) v))) ∧
      Nonempty (Cat.Path x.sg y.sg) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.sg (x.Γ (R ⧸ IsLocalRing.maximalIdeal R)))
        (Cat.closedWorld y.sg (y.Γ (S ⧸ IsLocalRing.maximalIdeal S)))) ∧ E.ReadPoint F M := by
  have path := marked_path B D (target_residue E.coords) (target_residue F.coords)
    p q a.inputs b.inputs roots cos u₁ u₂ J' α δ β
  constructor
  · intro eq
    have z := (transport ((C R G).data k) ((C S H).data k)
      (Standard.target k B.generator (target_residue E.coords))
      (Standard.target k D.generator (target_residue F.coords))
      (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ J' α δ β).mp eq
    have h := (read_fixed E F M ((α.trans β).trans δ.symm) B D p q a b roots cos
      x y g g' x₁ x₂ u₁ u₂).mp z
    exact ⟨path.mp eq,h.2⟩
  · exact fun h => path.mpr h.1

include roots cos g g' x₁ x₂ in
theorem fork
    (d : PrimeGrowth.Three R) (d' : PrimeGrowth.Three S)
    (h : J'.chart.phiStar J'.chart β 3 ''
       marked ((C R G).data k) (Standard.target k B.generator (target_residue E.coords))
         (p.relabel (actual k)) u₁ J' α =
       marked ((C S H).data k) (Standard.target k D.generator (target_residue F.coords))
         (q.relabel (actual k)) u₂ J' δ) :
    E.ReadPoint F M ∧ (E.ResidualContact F M → Nonempty (R ≃ₐ[k] S)) := by
  have read := ((point E F M B D p q a b roots cos x y g g' x₁ x₂ u₁ u₂ J' α δ β).mp h).2.2.2
  exact ⟨read,fun contact => (E.finish F M roots d d' read contact).2.2⟩
end First
end HigherReconstruction.D5Contact.Formal.Geometry
