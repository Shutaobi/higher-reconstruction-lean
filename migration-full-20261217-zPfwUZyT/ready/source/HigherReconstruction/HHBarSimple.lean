import Mathlib.Algebra.Algebra.Opposite
import HigherReconstruction.HHBarResolution
import HigherReconstruction.HHArityComparison

/-!
# §4 (4.2): from the normalized Q-bar resolution to simple factors over E

The only external comparison is the usual Q-bar resolution, on the
evaluated complex S ⊗ B → T with both signed endpoint actions. The unary
quasi-isomorphism is expressed on literal homology. The convention for
p is the initial degree of the three-term slice, so Ext has degree p+1.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.HHArityCone
  HigherReconstruction.Spine.Coefficients MulOpposite

noncomputable def rightAct (k R S : Type*) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S] :
    RightAct k R S where
  act := {
    toFun := fun a => {
      toFun := fun s => op a • s
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := by
        intro r s
        simp only [RingHom.id_apply]
        rw [← IsScalarTower.algebraMap_smul Rᵐᵒᵖ r s, ← mul_smul,
          ← Algebra.commutes r _, mul_smul, IsScalarTower.algebraMap_smul]
    }
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro s
      change op (a+b) • s = op a • s + op b • s
      rw [op_add,add_smul]
    map_smul' := by
      intro r a
      apply LinearMap.ext
      intro s
      change op (r • a) • s = r • op a • s
      rw [op_smul,smul_assoc]
  }
  one s := by change op (1:R) • s = s; rw [op_one,one_smul]
  mul a b s := by change op (a*b) • s = op b • op a • s; rw [op_mul,mul_smul]

variable {k A B R S T : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

@[simp] theorem rightAct_apply [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    (a : R) (s : S) : (rightAct k R S).act a s = op a • s := rfl

@[simp] theorem rightHom_apply [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T] (a b : R) (h : S →ₗ[k] T) (s : S) :
    let D := homActions (rightAct k R S) (rightAct k R T)
    D.left a (D.right b h) s = op b • h (op a • s) := rfl

variable (U : RightAct k R S) (W : RightAct k R T)
  {M : Model k A R} {N : Model k B R} (t : Transition M N)
  (minimal : M.d₁ = 0)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))

include minimal qi in
theorem unaryQuasi : HHArityCone.Word.Quasi (unary t.f) N.d₁ := by
  obtain ⟨reflect,lift⟩ := (Unary.minimal_iff minimal).mp ((Unary.bijective_iff _).mp qi)
  exact ⟨reflect,lift⟩

/-- Eq. (4.2), from an actual unary quasi-isomorphism plus the ordinary
two-ended bar-resolution identification on the Q side alone. -/
noncomputable def eq42 (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) {Ext : Type*} (resolution : (evaluatedSystem U W N).H p ≃ Ext) :
    (bar M (homActions U W)).H p ≃ Ext :=
  t.toExt (homActions U W) minimal (unaryQuasi t minimal qi) p (barExt U W p resolution)

include minimal qi in
/-- After precomposition by the actual pullback, the resulting comparison
is exactly evaluation followed by resolution; there is no existential choice
of an unrelated equivalence on cohomology. -/
theorem eq42_pull (p : ℤ) {Ext : Type*} (resolution : (evaluatedSystem U W N).H p ≃ Ext)
    (x : (bar N (homActions U W)).H p) :
    eq42 U W t minimal qi p resolution ((t.pullback (homActions U W)).onH p x) =
      resolution (evalH U W N p x) := by
  let e := t.comparison (homActions U W) minimal (unaryQuasi t minimal qi) p
  change resolution (evalH U W N p (e.symm (e x))) = _
  rw [e.symm_apply_apply]

include minimal qi in
theorem eq42_leaf (p : ℤ) {I : Type*} {Ext : I → Type*} (i : I)
    (resolution : (evaluatedSystem U W N).H p ≃ Ext i) :
    FiniteFactors Ext ((bar M (homActions U W)).slice p) :=
  .simple i (eq42 U W t minimal qi p resolution)

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.eq42
#print axioms HigherReconstruction.HHBarMap.eq42_pull
#print axioms HigherReconstruction.HHBarMap.eq42_leaf

