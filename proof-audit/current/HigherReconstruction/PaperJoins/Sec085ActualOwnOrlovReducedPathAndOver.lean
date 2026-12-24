import HigherReconstruction.PaperJoins.Sec085ActualOverFromOwnReducedPathAndFreeColumnRead
import HigherReconstruction.KNNatural

/-! Actual same-site BRTV/Orlov route on the chosen physical matrix
factorization. Its naturality is required only on actual even probes
and their cokernel arrows. KNNatural supplies the marked module dg
zigzag; the literal stable-class quotient and the verified free-column
comparison produce Over, with no arbitrary reduced path input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined
open Fibre.McKay
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
universe u v
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ j,AddCommGroup (A j)] [∀ j,Module (centralRing K) (A j)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable (b : MarkedComparison s A D) (p : Presented D) (hilb : MOV.Hilbert D)
variable {Perf : Cat.Perfect.{u,u+1} K}
local instance : Module.Finite (Local.BaseRing c) (FreeComponent.Column (Local.BaseRing c) M) :=
  ExactImage.finiteColumn (Local.BaseRing c) M
variable (r : FreeComponent.AtColumn Perf (Local.BaseRing c) M)

open Fibre.MF.ProbeModel

theorem originalActualOwnOrlovReducedPathAndOver85
    (o : ProbeModel.Orlov (Reduction.equation c) r.sg r.Γ)
    (natural : o.Natural r.image b.U.mf)
    (on : r.onCoefficients) :
    ∃ z : Zigzag (Roll.L K b.U.mf) (r.sg.B.endDG (r.Γ M)),
      (∀ v : b.U.mf.ZE K,
        r.sg.B.cohom (r.Γ M) (r.Γ M) 0
          (z.equiv 0 ((Roll.classesE K b.U.mf (i:=0) rfl).q v)) =
            r.image.stableClass
              (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (b.U.frame.act v))) ∧
      (b.U.exhibit b.φ b.match_disk (r.fromReduced z) p hilb b.θ b.j).Over
        r.booth (actualClosedCanon85 b) := by
  obtain ⟨z,hz⟩ := o.marked_module r.image b.U.frame natural
  have read (v : b.U.mf.ZE K) :
      r.sg.B.cohom (r.Γ M) (r.Γ M) 0
        (z.equiv 0 ((Roll.classesE K b.U.mf (i:=0) rfl).q v)) =
          r.image.stableClass
            (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (b.U.frame.act v)) := by
    apply Subtype.ext
    exact (hz v).trans (r.image.stable_mk r.free (b.U.frame.act v)).symm
  exact ⟨z,read,originalActualOverFromOwnReducedPathAndFreeColumnRead85 b p hilb r on z read⟩

#print axioms originalActualOwnOrlovReducedPathAndOver85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
