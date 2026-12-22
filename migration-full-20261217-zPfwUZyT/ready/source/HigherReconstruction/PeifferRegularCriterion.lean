import HigherReconstruction.PeifferStableIW
import HigherReconstruction.PeifferNoSummand
import HigherReconstruction.PeifferGenerator

/-! # First and full fixed-φ tests with geometric inputs on stable Hom

The caller specifies the nonfree complement M only. It is nonzero
with no free summand and free off a locus of dimension ≤1. In the two
Chart.Duality inputs the ring of the AR argument is the independently
defined stable End(M) and the quotient has kernel its m-power torsion.
The ordinary algebra isomorphism tested is still φ on the actual H⁰.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite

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
set_option maxHeartbeats 800000

local instance neActual : Nontrivial ((C T G).A k) := Standard.nonzero k inferInstance

variable (φ : (C T G).A k ≃ₐ[k] (C U H).A k) (B : Locus T G) (D : Locus U H)
  (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced ((C T G).data k)).Choice} {r : (balanced ((C U H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator resT).chart
    (Standard.cech k B.generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
    (Standard.cech k D.generator resU) (pull (actual k) (Kernel.actions r)))

theorem first_regular
    (u₁ : (balanced ((C T G).data k)).Choice) (u₂ : (balanced ((C U H).data k)).Choice) :
    windowOver ((C T G).data k) ((C U H).data k) φ ↔
      EqualCyclic ((C T G).data k) ((C U H).data k) φ
        (Standard.target k B.generator resT) (Standard.target k D.generator resU) (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ :=
  first_pack ((C T G).data k) ((C U H).data k) φ
    (Standard.target k B.generator resT) (Standard.target k D.generator resU) (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂

variable (a₃ : COS.ThreeData (presentation ((C T G).data k))) (b₃ : COS.ThreeData (presentation ((C U H).data k)))
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a₃.M a₃.m)

include a₃ b₃ roots cos in
theorem full_regular
    (u₁ : (balanced ((C T G).data k)).Choice) (u₂ : (balanced ((C U H).data k)).Choice) :
    fullOver ((C T G).data k) ((C U H).data k) φ ↔
      EqualCyclic ((C T G).data k) ((C U H).data k) φ
        (Standard.target k B.generator resT) (Standard.target k D.generator resU) (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ :=
  (full_iff_window ((C T G).data k) ((C U H).data k) φ a₃ b₃ roots T resT cos).trans
    (first_regular φ B D resT resU p q u₁ u₂)

#print axioms first_regular
#print axioms full_regular
end Adjoined
end HigherReconstruction.PeifferBar

