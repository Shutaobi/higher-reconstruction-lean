import HigherReconstruction.HHCOSPath
/-! Independence of the unary transfer through a literal strict edge, once
both cohomology markings are fixed. No comparison of higher components. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open COS HHBarMap.DGSide
universe u
variable {k : Type u} [Field k] {X Y : AlgebraDG k}
  {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {n : ℤ} (e : Edge X Y) (α : V ≃ₗ[k] H X n) (β : W ≃ₗ[k] H Y n)

/-- Only the source section and target projection are used in this
unary component of a prescribed two-way transfer. -/
structure MarkedUnary where
  up : V →ₗ[k] At.cycles X.W X.d n
  down : Y.T →ₗ[k] W
  up_mark : ∀ v, (At.boundaries X.W X.d n).mkQ (up v) = α v
  down_mark : ∀ z : At.cycles Y.W Y.d n,
    down z.val = β.symm ((At.boundaries Y.W Y.d n).mkQ z)

namespace MarkedUnary
variable {α β}
def across (P : MarkedUnary α β) : V →ₗ[k] W :=
  P.down.comp (e.f.alg.toLinearMap.comp ((At.cycles X.W X.d n).subtype.comp P.up))

theorem across_apply (P : MarkedUnary α β) (v : V) :
    P.across e v = β.symm (e.equiv n (α v)) := by
  change P.down (e.f.alg (P.up v).val) = _
  erw [P.down_mark (e.f.cycles n (P.up v))]
  rw [← e.f.onH_mk n (P.up v), P.up_mark]
  rfl

theorem across_eq (P Q : MarkedUnary α β) : P.across e = Q.across e :=
  LinearMap.ext fun v => (P.across_apply e v).trans (Q.across_apply e v).symm

/-- The actual singleton columns agree coefficientwise in the given
signed frames, without any assumptions of row equality. -/
theorem coefficient_eq {A B : Type u} {a : (A →₀ k) ≃ₗ[k] V} {b : (B →₀ k) ≃ₗ[k] W}
    (P Q : MarkedUnary α β) (i : A) (j : B) :
    b.symm (P.across e (a (Finsupp.single i 1))) j =
      b.symm (Q.across e (a (Finsupp.single i 1))) j := by
  rw [P.across_eq e Q]

#print axioms across_apply
#print axioms coefficient_eq
end MarkedUnary
end HigherReconstruction.HHPrimitive.Anchor
end
