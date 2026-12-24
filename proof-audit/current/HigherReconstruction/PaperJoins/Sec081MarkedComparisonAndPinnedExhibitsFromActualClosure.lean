import HigherReconstruction.PaperJoins.Sec081ActualBothFibresFromSameOriginalResultIdentifiedWired
import HigherReconstruction.HQSurface

/-! The original marked comparison and its pinned Exhibits, from the
same proven physical models without requiring an auxiliary global
matrix chart frame.  The ordinary classification still constructs the
syzygy involution and the genuine conjugating odd shift. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel Odd
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold Simples
open Chart Fibre.McKay Fibre.MF
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
attribute [local instance] Disk.Ordered.scalars local_ring noeth MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
    [IsScalarTower K (Local.BaseRing c) M] [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ i,AddCommGroup (A i)] [∀ i,Module (centralRing K) (A i)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}

theorem originalMarkedComparisonFromActuallyClosedInputs81
    (r : Result c M) (h : Identified s)
    (wires : ∀ (T : Model c M) (q : T.actualCut), Wired s T q A)
    (mck : McKayClass K A) (p : Presented D) :
    Nonempty (MarkedComparison s A D) := by
  obtain ⟨U,φ,q,θ,e,z,m,w,d,_,hz,marks,kz⟩ :=
    originalBothFibresFromActuallyClosedMarkedInputs81 r h wires mck p
  obtain ⟨σ,inv,act,j,words⟩ := U.project_shift mck e
    (fun i => (U.mf.cut (actual K)).flip.cycles (z i)) kz
  exact ⟨⟨U,φ,q,θ,e,z,m,w,d,hz,marks,kz,σ,inv,act,j,words⟩⟩

theorem originalPinnedComparisonFromActuallyClosedInputs81
    (r : Result c M) (h : Identified s)
    (wires : ∀ (T : Model c M) (q : T.actualCut), Wired s T q A)
    (mck : McKayClass K A) (p : Presented D) (hilb : MOV.Hilbert D) (base : Block.RootCondition K) :
    ∃ b : MarkedComparison s A D, ∀ {L : AlgebraDG K}
      (path : Zigzag (Roll.L K b.U.mf) L),
      (b.U.exhibit b.φ b.match_disk path p hilb b.θ b.j).Pinned := by
  obtain ⟨v,hv⟩ := Odd.squares base (-1)
  rw [pow_two] at hv
  obtain ⟨b⟩ := originalMarkedComparisonFromActuallyClosedInputs81 r h wires mck p
  exact ⟨b,fun path => b.pinned p hilb path mck v hv⟩

#print axioms originalMarkedComparisonFromActuallyClosedInputs81
#print axioms originalPinnedComparisonFromActuallyClosedInputs81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
