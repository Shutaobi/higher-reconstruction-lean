import HigherReconstruction.HRMarkedActualPanelDegreeZero

/-!
# Exact linearity gate for the actual one-object panel endpoint

Mere `Hoch.Model` data and the restrictions in `Hoch.Panels` do not
fix the linear normalization of its class map.  In fact, simultaneously
replace every `P.cls c` by `P.cls c + P.groups.one` and leave the
graded groups and all transfers unchanged.  Bijection by translation
retains `onto` and `exactness`.  Linearity and `Hoch.Transfer.one`
retain every `FullMap.induces` on the actual `Cycle.restrict`.
All graph and density bijectivity conditions are unchanged.  But where
`one ≠ 0`, a retained canonical unit representative no longer has
class `one`.  This is an interface diagnostic, not a counterexample
to Keller or to a manuscript theorem.

Keller, *Derived invariance of higher structures on the Hochschild
complex*, https://webusers.imj-prg.fr/~bernhard.keller/publ/dih.pdf ,
§4.2 takes cohomology of the k-linear product total cochain complex.
§4.3 restricts actual cochains for a fully faithful dg functor;
§§4.5–4.6 use those restrictions for the triangular bridge.
Therefore the canonical class map is linear on cycles of that complex.
For this Lean endpoint, the remaining obligation is that the canonical
quotient and these restrictions have actually been supplied in the
chosen `Theory.atCat` models, with the same suspended convention
(Walk degree 0 = bar degree −1) and literal signed representatives.
A bare `Panels` cannot supply that conclusion.  `Standard.graded`
and `Standard.bracket` record the all-degree endpoint conventions;
Keller's cochain comparison is separate from any one-frame decoder.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch

universe u v r
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    (P₀ : Hoch.Model.{u,max u v,0,r} (Table.single U))

variable (q : D.bar.cycles (-1) →ₗ[k] P₀.groups.X (-1))
    (literal : ∀ c, q (MonoObject.symbolAt N c) = P₀.cls c)

include literal in
private theorem actualZeroFactor_surj : Function.Surjective q := by
  intro x
  obtain ⟨c,rfl⟩ := P₀.onto x
  exact ⟨MonoObject.symbolAt N c,literal c⟩

include literal in
theorem audit_panel_zero_factor (z : D.bar.cycles (-1)) :
    audit_panel_zero_equiv N P₀ (q z) = D.bar.cls (-1) z := by
  let c : Walk.Cycle (Table.single U) 0 := zeroDown (toWalk N z)
  have h : MonoObject.symbolAt N c = z := all_symbols N z
  calc
    audit_panel_zero_equiv N P₀ (q z) =
        audit_panel_zero_equiv N P₀ (q (MonoObject.symbolAt N c)) :=
      congrArg (fun w => audit_panel_zero_equiv N P₀ (q w)) h.symm
    _ = audit_panel_zero_equiv N P₀ (P₀.cls c) :=
      congrArg (fun w => audit_panel_zero_equiv N P₀ w) (literal c)
    _ = D.bar.cls (-1) (MonoObject.symbolAt N c) := audit_panel_zero_class N P₀ c
    _ = D.bar.cls (-1) z := congrArg (D.bar.cls (-1)) h

/-- Exactly the existing set-equivalence, with addition and scalar
multiplication descended from the same literal cycles on both sides. -/
def audit_panel_zero_linear : P₀.groups.X (-1) ≃ₗ[k] D.bar.HH (-1) where
  toEquiv := audit_panel_zero_equiv N P₀
  map_add' x y := by
    obtain ⟨a,rfl⟩ := actualZeroFactor_surj N P₀ q literal x
    obtain ⟨b,rfl⟩ := actualZeroFactor_surj N P₀ q literal y
    change audit_panel_zero_equiv N P₀ (q a + q b) =
      audit_panel_zero_equiv N P₀ (q a) + audit_panel_zero_equiv N P₀ (q b)
    rw [← map_add q, audit_panel_zero_factor N P₀ q literal (a+b),
      audit_panel_zero_factor N P₀ q literal a, audit_panel_zero_factor N P₀ q literal b,
      map_add]
  map_smul' a x := by
    obtain ⟨z,rfl⟩ := actualZeroFactor_surj N P₀ q literal x
    change audit_panel_zero_equiv N P₀ (a • q z) =
      a • audit_panel_zero_equiv N P₀ (q z)
    rw [← map_smul q, audit_panel_zero_factor N P₀ q literal (a • z),
      audit_panel_zero_factor N P₀ q literal z, map_smul]

/-- The necessary/sufficient local field is a linear cycle-class map
on the same representatives, not an assumed transfer of HH groups. -/
theorem audit_panel_zero_linear_iff :
    (∃ q : D.bar.cycles (-1) →ₗ[k] P₀.groups.X (-1),
      ∀ c, q (MonoObject.symbolAt N c) = P₀.cls c) ↔
    (∃ f : P₀.groups.X (-1) ≃ₗ[k] D.bar.HH (-1),
      ∀ c, f (P₀.cls c) = D.bar.cls (-1) (MonoObject.symbolAt N c)) := by
  constructor
  · rintro ⟨Q,hQ⟩
    exact ⟨audit_panel_zero_linear N P₀ Q hQ, audit_panel_zero_class N P₀⟩
  · rintro ⟨f,hf⟩
    refine ⟨f.symm.toLinearMap.comp (D.bar.cls (-1)), ?_⟩
    intro c
    change f.symm (D.bar.cls (-1) (MonoObject.symbolAt N c)) = P₀.cls c
    rw [← hf c, f.symm_apply_apply]

/-- The unit is a separately testable compatibility of the original
model's distinguished value with its zero-arity identity cycle. -/
theorem audit_panel_zero_unit_iff :
    audit_panel_zero_equiv N P₀ P₀.groups.one =
      D.bar.cls (-1) (MonoObject.identityAt N) ↔
    P₀.groups.one = P₀.cls (Walk.Cycle.fromCenter (MonoObject.strictUnit U)) := by
  rw [show D.bar.cls (-1) (MonoObject.identityAt N) =
      audit_panel_zero_equiv N P₀ (P₀.cls (Walk.Cycle.fromCenter (MonoObject.strictUnit U))) from
    (audit_panel_zero_class N P₀ _).symm]
  exact ⟨(audit_panel_zero_equiv N P₀).injective,
    congrArg (fun z => audit_panel_zero_equiv N P₀ z)⟩

#print axioms audit_panel_zero_factor
#print axioms audit_panel_zero_linear
#print axioms audit_panel_zero_linear_iff
#print axioms audit_panel_zero_unit_iff
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
