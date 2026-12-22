import HigherReconstruction.PeifferKoszulStage
import HigherReconstruction.PeifferOrdEnhanced

/-! # Geometric inputs for the sign computation, with no IW premise -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] neActual Corner.finite
variable {k T U G H : Type u} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]
  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
  {K : Cat.Perfect.{u,v} k} {a : Comparisons ((C T G).data k)} {b : OrdinaryNCCR ((C U H).data k) U}


structure SignGeometry (K : Cat.Perfect.{u,v} k) (a : Comparisons ((C T G).data k)) where
  perf : Cat.World.{u,v} k
  sg : Cat.World.{u,v} k
  Γ : ∀ (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N], sg.O
  image : ExactImage T sg.G Γ
  reps : ExactImage.Covers T sg.G Γ
  free : sg.G.IsZero (Γ T)
  shifts : sg.G.Shifts
  cones : sg.G.Cones
  model : Cat.DG.Model perf.B
  f : perf.O → sg.O
  F : Cat.Functor perf.G sg.G f
  Q : perf.O
  comparison : Cat.DG.Presentation a.booth perf.B sg.B F Q (Γ G)
  universal : model.Target sg.B (f Q)
  keller : K.Keller model Q


namespace SignGeometry
variable (x : SignGeometry K a) (y : Geometric K b)
    (d : ThirdProjective (Module.End T (T × G))ᵐᵒᵖ)

include d in
theorem generates : x.sg.G.Generator (x.Γ G) :=
  x.image.singular x.shifts x.cones x.reps x.free G
    (ThirdProjective.finite (Module.End T (T × G))ᵐᵒᵖ T d)

include d in
theorem path {φ : (C T G).A k ≃ₐ[k] (C U H).A k}
    (z : fullOver ((C T G).data k) ((C U H).data k) φ) :
    Nonempty (Cat.Path x.sg y.sg) := by
  obtain ⟨p,_⟩ := z
  obtain ⟨q,c⟩ := K.between x.keller y.keller x.comparison.generator y.comparison.generator
    x.comparison.source y.comparison.source p
  exact (Cat.DG.Model.full x.comparison y.comparison a.period b.period x.universal y.universal
    q c (x.generates d) y.generates).2.2

#print axioms generates
#print axioms path
end SignGeometry

variable {Λ S : Type u} [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] [Nontrivial Λ]

def Ready : Prop :=
  ∀ (i : Comparisons W), COS.HasEnvelope i.transfer.M i.transfer.m →
    ∃ D : ThreeData (presentation W), COS.HasEnvelope D.M D.m

open ResidueDual.Node
variable {W} [CommRing S] [Algebra k S] {r : Reflection k S}
  (Y : Auslander W.words r) [NeZero (2:k)]
  (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar)
  (hS : ThirdProjective S)

include Y P stable hS in
theorem ready_of_axes : Ready W :=
  fun i env => ⟨koszulStage Y P stable hS i,env⟩

#print axioms ready_of_axes
end HigherReconstruction.PeifferBar.Adjoined
