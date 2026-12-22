import HigherReconstruction.D5GeoDualSections
import HigherReconstruction.GGZariski

/-!
The free-column push map of the original augmented algebra itself:
recover it from the actual marked augmentation and the two affine
opens, not from an unspecified replacement equivalence.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open GenericDoubleRoot Singular Cech
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
section
variable {K : Type u} [Field K] [CharZero K] {c : K}
local notation "R" => Local.BaseRing c
/-- Retain the precise algebra morphism for use on cochains. It is not
enough to know that some isomorphic algebra acts on an abstract packet. -/
theorem pushed_on_original
    {Γ E : Type u} [Ring Γ] [Ring E] [Algebra R Γ] [Algebra R E]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (i : Γ →ₐ[R] E) [Module.Finite R i.range]
    {d₀ : E →ₗ[R] N 0} {d : ∀ n, N n →ₗ[R] N (n+1)}
    (ac : Augmented (M:=N) i.toLinearMap d₀ d)
    {F : Trace.Frame R E} {H : ∀ n, Trace.Frame R (N n)} {Ext : ℕ → Type*}
    (du : Nonempty (Trace.ProperDuality F H i.range Ext d₀ d))
    (u : i.range →ₐ[R] Module.End R (R × M))
    (j : (R × M) →ₗ[R] i.range) (one : ∀ x, u (j x) (1,0) = x)
    (off : Zariski.Off c u.toLinearMap) :
    Function.Bijective (u.comp i.rangeRestrict) := by
  obtain ⟨du⟩ := du
  letI : Module.IsReflexive R i.range := Cech.reflexive ac du
  have bij := (Local.pair c).push_bijective j (Local.column_injective i u j one) u
    (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)).2
  have bij' : Function.Bijective i.rangeRestrict :=
    ⟨fun x y e => ac.inject (congrArg Subtype.val e),i.rangeRestrict_surjective⟩
  exact bij.comp bij'

#print axioms pushed_on_original
end
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
