import HigherReconstruction.D5GeoOrbitClass
import HigherReconstruction.PeifferNCCRCriterion
/-! An actual orbit equality is precisely a full dg zigzag with the
specified marking, under the individual threefold theorem inputs.
Neither the chosen β nor the fixed H⁰ identity is forgotten. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm HHPrimitive
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite
universe u
variable {k : Type u} [Field k]
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 135000

variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [IsAdicComplete (IsLocalRing.maximalIdeal T) T] [IsAdicComplete (IsLocalRing.maximalIdeal U) U]
  [IsDomain T] [IsDomain U]
  {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
open Standard


attribute [local instance] neActual

variable (B : Locus T G) (D : Locus U H)
  (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced ((C T G).data k)).Choice} {r : (balanced ((C U H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator resT).chart
    (Standard.cech k B.generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
    (Standard.cech k D.generator resU) (pull (actual k) (Kernel.actions r)))

variable (a : Inputs ((C T G).data k) T) (b : Inputs ((C U H).data k) U)
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a.transfer.M a.transfer.m)


variable (u₁ : (balanced ((C T G).data k)).Choice)
  (u₂ : (balanced ((C U H).data k)).Choice)
  {A : Type u} [Ring A] [Algebra k A] (D' : Pack k A)
  (α : (C T G).A k ≃ₐ[k] A) (δ : (C U H).A k ≃ₐ[k] A) (β : A ≃ₐ[k] A)

include a b roots cos in
theorem fixed_iff :
    D'.chart.phiStar D'.chart β 3 ''
       marked ((C T G).data k) (Standard.target k B.generator resT) (p.relabel (actual k)) u₁ D' α =
       marked ((C U H).data k) (Standard.target k D.generator resU) (q.relabel (actual k)) u₂ D' δ ↔
    fullOver ((C T G).data k) ((C U H).data k) ((α.trans β).trans δ.symm) :=
  (transport _ _ _ _ _ _ _ _ _ _ _ β).trans
    (fixed_phi _ B D resT resU p q a b roots cos u₁ u₂).symm

include a b roots cos in
theorem marked_path :
    D'.chart.phiStar D'.chart β 3 ''
       marked ((C T G).data k) (Standard.target k B.generator resT) (p.relabel (actual k)) u₁ D' α =
       marked ((C U H).data k) (Standard.target k D.generator resU) (q.relabel (actual k)) u₂ D' δ ↔
    ∃ z : COS.Zigzag (full ((C T G).data k)) (full ((C U H).data k)),
      ∀ v, δ (fullH0 ((C U H).data k) (z.equiv 0 v)) = β (α (fullH0 ((C T G).data k) v)) := by
  rw [fixed_iff B D resT resU p q a b roots cos u₁ u₂ D' α δ β]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun v => ?_⟩
    rw [h]
    exact δ.apply_symm_apply _
  · rintro ⟨z,h⟩
    refine ⟨z,fun v => δ.injective ?_⟩
    rw [h]
    exact (δ.apply_symm_apply _).symm
end First
end HigherReconstruction.D5Contact.Formal.Geometry
