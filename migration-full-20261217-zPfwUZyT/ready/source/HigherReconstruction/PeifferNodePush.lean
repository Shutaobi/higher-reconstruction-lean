import HigherReconstruction.PeifferNodeScalar
import HigherReconstruction.PeifferNodeMaps

/-! # Pushforward over the completed base

The algebraic step is unconditional: tensoring the polynomial sections
over the polynomial cone with the formal node gives the fixed and
anti-fixed modules, compatibly with evaluation on every tensor. No
flatness theorem is needed for these two identifications.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
  (r : Reflection k S) (s : r.base)

set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 800000
variable [NeZero (2:k)]

theorem extension (P : r.Axes) :
    Change.Identified (L:=↥(line k)) (N:=↥r.anti) (baseEval r s).toRingHom (lineEval r s) := by
  refine Change.identify (L:=↥(line k)) (N:=↥r.anti) (baseEval r s).toRingHom (lineEval r s) (lineA k) (lineB k) (cU k) (cV k) (cW k)
    (line_span k) (first_rel k) (second_rel k) ?_ ?_
  · rw [evalA,evalB]
    exact r.generators
  · rw [evalA,evalB]
    change ∀ a b : r.base, a • r.A = b • r.B →
      ∃ x y : r.base, a = baseEval r s (cW k)*x+baseEval r s (cV k)*y ∧
        b = baseEval r s (cU k)*x+baseEval r s (cW k)*y
    rw [evalW,evalV,evalU]
    exact Reflection.scalar_syzygy P

omit [NeZero (2:k)] in
def formalS (k : Type u) [Field k] : (reflection k).base :=
  ⟨includeLine k PowerSeries.X,by
    change negBoth k (PowerSeries.C (PowerSeries.C PowerSeries.X)) =
      PowerSeries.C (PowerSeries.C PowerSeries.X)
    rw [neg_C,rescale_constant]⟩

omit [NeZero (2:k)] in
def scalar (k : Type u) [Field k] : cone k →ₐ[k] (reflection k).base :=
  baseEval (reflection k) (formalS k)

omit [NeZero (2:k)] in
theorem axis_eval :
    scalar k ⟨axis k, cone_mon k (1,0,0) (by
      change (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2*0+0;decide)⟩ = formalS k := by
  apply Subtype.ext
  change atLine (reflection k) (formalS k) 0 (Finsupp.single (1,0,0) 1) = (formalS k).val
  rw [at_single]
  simp

omit [NeZero (2:k)] in
def Push : Prop :=
    Change.Identified (baseEval r s).toRingHom (baseEval r s).toRingHom.toSemilinearMap ∧
    Change.Identified (L:=↥(line k)) (N:=↥r.anti) (baseEval r s).toRingHom (lineEval r s) ∧
    baseEval r s (cU k) = r.u ∧
    baseEval r s (cV k) = r.v ∧
    baseEval r s (cW k) = r.w ∧
    lineEval r s (lineA k) = r.A ∧
    lineEval r s (lineB k) = r.B

theorem push_of_axes (P : r.Axes) : Push r s :=
  ⟨Change.regular _,extension r s P,evalU r s,evalV r s,evalW r s,evalA r s,evalB r s⟩

theorem pushforward : Push (reflection k) (formalS k) :=
  push_of_axes _ _ (axes k)

#print axioms axis_eval
#print axioms extension
#print axioms pushforward
end HigherReconstruction.ResidueDual.Node.Cech

