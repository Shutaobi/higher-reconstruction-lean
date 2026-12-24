import HigherReconstruction.HIEndpoint
import HigherReconstruction.HKOrbit

/-! The actual terminal chain-level comparison from the already proved
MCM result, actual marked ordinary algebra, literal surface columns, and
ordinary surface classification.  This directly consumes these genuine
outputs without requiring the older uniform Chart Trace.Frame model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open Chart
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
attribute [local instance] Disk.Ordered.scalars local_ring noeth MF.scalars central_local
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ i,AddCommGroup (A i)] [∀ i,Module (centralRing K) (A i)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}

theorem originalBothFibresFromActuallyClosedMarkedInputs81
    (r : Result c M) (h : Identified s)
    (wires : ∀ (T : Model c M) (q : T.actualCut), Wired s T q A)
    (mck : McKayClass K A) (p : Presented D) :
    ∃ (U : Model c M) (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c) (q : U.actualCut)
      (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P)
      (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)) (z : V → U.mf.ZE K),
      Matches s φ ∧ Wired s U q A ∧ U.Reads φ D θ ∧
      Nonempty (U.reduced.Shift K) ∧
      (∀ i, (U.markedEven φ).classes.q (z i) = Disk.vertex (Weyl.diskArc c) i) ∧
      (∀ i, (U.reducedEven.transport θ).classes.q
        ((U.mf.cut (actual K)).flip.cycles (z i)) = D.E i) ∧
      ∀ (i : V) (y : U.surface.Coker) (j : V),
        e (U.zeroFrame.act ((U.mf.cut (actual K)).flip.cycles (z i)) y) j =
        if j=i then e y j else 0 := by
  obtain ⟨φ,m⟩ := h
  obtain ⟨U⟩ := factor r
  obtain ⟨q⟩ := U.exists_cut
  let w := wires U q
  obtain ⟨e,z,hz,kz⟩ := w.projectors m
  obtain ⟨θ,read⟩ := U.identifies q r m p
  refine ⟨U,φ,q,θ,e,z,m,w,read,w.odd mck.orbit,hz,fun i => ?_,kz⟩
  have hv := read.2.2.1 i
  rw [←hz,MF.Even.spec_apply] at hv
  exact hv

#print axioms originalBothFibresFromActuallyClosedMarkedInputs81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
