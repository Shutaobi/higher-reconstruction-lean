import HigherReconstruction.PaperJoins.Sec081D5CovariantZero

/-! Flatness is NOT an input. For the simultaneous old binary G-equivariant
matrix model, the natural fixed-submodule inclusion is split by averaging,
so it remains injective after arbitrary base change, in particular tensoring
with the old closed residue field. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace HigherReconstruction.D5Contact.OriginalBinaryDescent81
universe v w u t
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {G : Type w} [Group G] [Fintype G]
variable (σ : G →* (M ≃ₗ[R] M))

def trueFixed : Submodule R M where
  carrier := {x | ∀ g, σ g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by intro x y hx hy g; rw [map_add,hx g,hy g]
  smul_mem' := by intro k x hx g; rw [map_smul,hx g]

-- w=1/|G| over the complex marked Kleinian surface. The ring here is
-- the actual invariant base acting on matrices, not a field of fractions.
def trueAverage (w : R) : M →ₗ[R] trueFixed σ where
  toFun x := ⟨w • ∑ h : G, σ h x, by
    intro g
    rw [map_smul,map_sum]
    apply congrArg (fun a : M => w • a)
    have perm : ∑ h : G, σ (g*h) x = ∑ h : G, σ h x :=
      Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    simpa only [map_mul,LinearEquiv.mul_apply] using perm⟩
  map_add' x y := by
    apply Subtype.ext
    change w • ∑ h : G, σ h (x+y) = w • ∑ h : G, σ h x + w • ∑ h : G, σ h y
    simp only [map_add,Finset.sum_add_distrib,smul_add]
  map_smul' k x := by
    apply Subtype.ext
    change w • ∑ h : G, σ h (k • x) = k • w • ∑ h : G, σ h x
    simp only [map_smul,←Finset.smul_sum,smul_comm w k]

theorem trueAverage_on_invariants (w : R) (hn : w * (Fintype.card G:R) = 1) (x : trueFixed σ) :
    trueAverage σ w x.val = x := by
  apply Subtype.ext
  change w • ∑ h : G, σ h x.val = x.val
  have fixed (g : G) : σ g x.val = x.val := x.property g
  rw [show (∑ h : G, σ h x.val) = ∑ _h : G, x.val from Finset.sum_congr rfl (fun h _ => fixed h)]
  simp only [Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R,smul_smul,hn,one_smul]

theorem trueMarkedFixedInclusionSurvivesNonflatBaseChange81
    (w : R) (hn : w * (Fintype.card G:R) = 1)
    (C : Type t) [CommRing C] [Algebra R C] :
    Function.Injective
      (TensorProduct.map (LinearMap.id : C →ₗ[R] C) (trueFixed σ).subtype) := by
  let f := TensorProduct.map (LinearMap.id : C →ₗ[R] C) (trueFixed σ).subtype
  let h := TensorProduct.map (LinearMap.id : C →ₗ[R] C) (trueAverage σ w)
  have split (z : C ⊗[R] trueFixed σ) : h (f z)=z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c x =>
      change TensorProduct.map _ (trueAverage σ w)
        (TensorProduct.map _ (trueFixed σ).subtype (c ⊗ₜ[R] x)) = c ⊗ₜ[R] x
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply, trueAverage_on_invariants σ w hn]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  exact Function.LeftInverse.injective split

#print axioms trueMarkedFixedInclusionSurvivesNonflatBaseChange81
end HigherReconstruction.D5Contact.OriginalBinaryDescent81
end
