import HigherReconstruction.PeifferButterflyKernel
import HigherReconstruction.PeifferBarTransport

/-!
# The direct two-arrow strictification theorem for two-term algebras

No enveloping adjunction or minimal transfer theorem is assumed.  The
two actual strict dg morphisms, their quasi-isomorphism proofs and their
effects on both cohomological labels all come from the graph quotient.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k A B Λ Γ U V : Type u} [Field k]
  [Ring A] [Ring B] [Ring Λ] [Ring Γ] [Algebra k A] [Algebra k B] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}

open HHPrimitive
variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b)
  (f : FixedPhi.FirstIso (minimal p s) (minimal q r))
variable [Nontrivial A] [Nontrivial B]

theorem presents (X : Extension k A Λ U) : HHSemi.Presents (Kernel.algebra X) :=
  HHSemi.presents_minimal _ (Kernel.strict X) (Kernel.minimal_unary X)
    (Kernel.strict_quasi X) (Fixed.coordinates _ _)

def span : COS.Span f.h0 (Kernel.algebra X) (Kernel.algebra Y) where
  middle := COS.side (Kernel.algebra (middle p q f))
  left := Edges.strictKernel (first p q f)
  right := Edges.strictKernel (second p q f)
  qleft := Edges.quasi (first p q f) (first_over p q f) (bij_X p q f)
  qright := Edges.quasi (second p q f) (second_over p q f) (bij_Y p q f)
  presents₁ := presents X
  presents₂ := presents Y
  commutes z := by
    have a := Edges.projected (first p q f) (Kernel.original (middle p q f))
      (Kernel.original X) (first_over p q f) z
    have b := Edges.projected (second p q f) (Kernel.original (middle p q f))
      (Kernel.original Y) (second_over p q f) z
    exact b.trans (congrArg f.h0 a.symm)

theorem odd (u : LinearMap.ker X.bd) :
    Edges.kernelClass Y (kernelMap p q f u) =
      (span p q f).zigzag.equiv ((-2:ℤ)+1) (Edges.kernelClass X u) := by
  obtain ⟨z,rfl⟩ := (bij_X p q f).2 u
  rw [kernelMap_eq,← Edges.mapped,← Edges.mapped]
  exact ((span p q f).zigzag_left ((-2:ℤ)+1) (Edges.kernelClass (middle p q f) z)).symm

theorem specified : Labelled.Both f.h0 (kernelMap p q f) :=
  ⟨(span p q f).zigzag,(span p q f).zigzag_commutes,odd p q f⟩

#print axioms span
#print axioms odd
#print axioms specified
end HigherReconstruction.PeifferBar.Butterfly

