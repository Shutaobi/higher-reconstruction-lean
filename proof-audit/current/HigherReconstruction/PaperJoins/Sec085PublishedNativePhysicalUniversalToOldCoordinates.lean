import HigherReconstruction.PaperJoins.Sec085PublishedPhysicalDGUniversalPropertiesAtRecognizedCharts
import HigherReconstruction.PaperJoins.Sec085OldRoofIffGenuineNativePhysicalRoof

/-! Precise named external form of the genuine literature universal
properties, phrased only for small physical native roofs. The old
display of every incoming/outgoing quasi-functor is now read by the
proved model dictionary. An external input does not postulate an
old raw Cochains.Map, an old Roof, an independently chosen endpoint,
or an original theorem. The named small physical model is still
explicit: no unrestricted resizing of an arbitrary native roof. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
universe u
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1500000
variable {k : Type u} [Field k]

structure PublishedNativePhysicalDGUniversal85 (k : Type u) [Field k] : Prop where
  ordinaryVerdier : ∀ {O U : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k C] [Enriched k V] [Enriched k D]
    {A : DG k C} {W : DG k V} {q : Functor C V id} {L : DG k D}
    (v : Quotient A W q C.Intrinsic),
    A.chain.table.Pretriangulated → L.chain.table.Pretriangulated →
    GenuineOldPeriodicDGRead85 A → GenuineOldPeriodicDGRead85 W → GenuineOldPeriodicDGRead85 L →
    PhysicalLiteralDrinfeldChart85 v → Descent q C.Intrinsic D
  drinfeld162 : ∀ {O U : Type (u+1)}
    {C V : HigherReconstruction.Periodic.Cat.{u} O}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k C] [Enriched k V] [Enriched k D]
    {A : DG k C} {W : DG k V} {q : Functor C V id} {L : DG k D}
    (v : Quotient A W q C.Intrinsic),
    (pre : A.chain.table.Pretriangulated) → (preL : L.chain.table.Pretriangulated) →
    (ra : GenuineOldPeriodicDGRead85 A) → (rw : GenuineOldPeriodicDGRead85 W) →
    (rt : GenuineOldPeriodicDGRead85 L) → PhysicalLiteralDrinfeldChart85 v →
    ∀ {f : O → U} {F : Functor C D f},
      NativePhysicalSmallRoofWitness85 A L F ra rt →
      (∀ X, C.Intrinsic X → D.IsZero (f X)) →
      ∃ (g : O → U) (J : Functor V D g),
        Nonempty (Natural (q.follow J) F) ∧ NativePhysicalSmallRoofWitness85 W L J rw rt
  keller410 : ∀ {O I U : Type (u+1)}
    {V : HigherReconstruction.Periodic.Cat.{u} O}
    {K : HigherReconstruction.Periodic.Cat.{u} I}
    {D : HigherReconstruction.Periodic.Cat.{u} U}
    [Enriched k V] [Enriched k K] [Enriched k D]
    {W : DG k V} {Z : DG k K} {j : O → I} {ι : Functor V K j} {L : DG k D}
    (r : SplitClosure W Z ι),
    (rw : GenuineOldPeriodicDGRead85 W) → (rz : GenuineOldPeriodicDGRead85 Z) →
    (rt : GenuineOldPeriodicDGRead85 L) → PhysicalSplitMoritaCriterion85 r →
    L.chain.table.Pretriangulated →
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L.chain.table) →
    D.Complete → ∀ {f : O → U} {G : Functor V D f},
      NativePhysicalSmallRoofWitness85 W L G rw rt →
      ∃ (g : I → U) (H : Functor K D g),
        Nonempty (Extends ι G H) ∧ NativePhysicalSmallRoofWitness85 Z L H rz rt

/-- The old represented universal properties are deductions from
the physical named universal properties and the bidirectional
actual small-roof model dictionary. -/
def PublishedNativePhysicalDGUniversal85.toOldCoordinates
    (pub : PublishedNativePhysicalDGUniversal85 k) : PublishedPhysicalDGUniversal85 k where
  ordinaryVerdier := pub.ordinaryVerdier
  drinfeld162 := by
    intro O U C V D _ _ _ A W q L v pre preL ra rw rt chart f F roof kill
    have h := (oldRoofIffGenuineNativeSmallPhysicalRoof85 A L F ra rt).mp ⟨roof⟩
    obtain ⟨g,J,n,H⟩ := pub.drinfeld162 v pre preL ra rw rt chart h kill
    exact ⟨g,J,n,(oldRoofIffGenuineNativeSmallPhysicalRoof85 W L J rw rt).mpr H⟩
  keller410 := by
    intro O I U V K D _ _ _ W Z j ι L r rw rz rt criterion pre kar complete f G roof
    have h := (oldRoofIffGenuineNativeSmallPhysicalRoof85 W L G rw rt).mp ⟨roof⟩
    obtain ⟨g,H,n,P⟩ := pub.keller410 r rw rz rt criterion pre kar complete h
    exact ⟨g,H,n,(oldRoofIffGenuineNativeSmallPhysicalRoof85 Z L H rz rt).mpr P⟩

#print axioms PublishedNativePhysicalDGUniversal85.toOldCoordinates
end HigherReconstruction.Periodic.Cat.DG
end
