import HigherReconstruction.PeifferKoszulSignExt
import HigherReconstruction.PeifferKoszulSimple

/-! # Actual H⁰-simples, top multiplicity and dg transfer
No Matlis or IW duality for arbitrary finite modules is used. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

open PeifferBar.NCCR HHPrimitive HHBarMap
namespace Auslander
variable (Y : Auslander W r) [NeZero (2:k)]

variable {A : Type u} [Ring A] [Algebra k A] (q : Λ →ₐ[k] A)
    (φ : A ≃ₐ[k] O k)
    (agree : ∀ b : Λᵐᵒᵖ, AxisSimple.res (AxisSimple.right φ) ((AlgHom.op q) b) = Y.signPoint b)

set_option maxHeartbeats 1100000
include agree

omit [NeZero (2:k)] in
theorem quotient_sign (V : Type u) [AddCommGroup V] [Module k V] [Module Aᵐᵒᵖ V]
    [IsScalarTower k Aᵐᵒᵖ V] [IsSimpleModule Aᵐᵒᵖ V] :
    letI := res q V
    Y.AtSign V := by
  letI := res q V
  intro b v
  rw [←agree]
  exact AxisSimple.scalar (AxisSimple.right φ) ((AlgHom.op q) b) v

variable [Nontrivial Λ] (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar)

include Y P stable in
theorem sign_simple (V U : Type u) [AddCommGroup V] [Module k V] [Module Aᵐᵒᵖ V]
    [IsScalarTower k Aᵐᵒᵖ V] [IsSimpleModule Aᵐᵒᵖ V]
    [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
    [IsScalarTower k Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U] :
    letI := res q V
    letI := res q U
    letI := tower q V
    letI := tower q U
    Nonempty (Ext k Λ V U 3 ≃ₗ[k] k) := by
  letI := res q V
  letI := res q U
  letI := tower q V
  letI := tower q U
  obtain ⟨v,nv,gen⟩ := AxisSimple.rank_one (AxisSimple.right φ) V
  obtain ⟨e⟩ := Y.ext_sign (Y.quotient_sign q φ agree U) P stable (Y.quotient_sign q φ agree V) v nv gen
  exact ⟨e.trans (AxisSimple.line (AxisSimple.right φ) U).symm⟩

variable {I Q : Type u} [Ring Q] [Algebra k Q] {M : Model k I A} (D : DGSide M Q)

include Y P stable in
theorem delta_sign (bcl : PeifferBar.NCCR.Restriction D q) : Rebase.TopDelta D 3 := by
  intro V U _ _ _ _ _ _ _ _ _ _
  let θ := AxisSimple.right φ
  haveI : FiniteDimensional k V := Module.Finite.of_surjective
    (AxisSimple.line θ V).toLinearMap (AxisSimple.line θ V).surjective
  haveI : FiniteDimensional k U := Module.Finite.of_surjective
    (AxisSimple.line θ U).toLinearMap (AxisSimple.line θ U).surjective
  letI := res q V
  letI := res q U
  letI := tower q V
  letI := tower q U
  obtain ⟨e⟩ := bcl V U 3
  obtain ⟨g⟩ := Y.sign_simple q φ agree P stable V U
  rw [if_pos (show Nonempty (V ≃ₗ[Aᵐᵒᵖ] U) from ⟨AxisSimple.iso θ V U⟩)]
  exact (e.trans g).finrank_eq.trans (Module.finrank_self _)

omit agree

include Y P stable in
theorem delta_axis {N : Model k I W.fragment.H0} (D' : DGSide N Q)
    (bcl : PeifferBar.NCCR.Restriction D' W.fragment.q) : Rebase.TopDelta D' 3 :=
  Y.delta_sign W.fragment.q Y.series (fun _ => rfl) P stable D' bcl

#print axioms delta_axis
#print axioms sign_simple
#print axioms delta_sign
end Auslander
end HigherReconstruction.ResidueDual.Node
