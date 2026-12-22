import HigherReconstruction.D5GeoCechSquare
import HigherReconstruction.HDSurface

/-! Interface between the literal finite affine cover and the completed marked
surface package. Comparison of a pulled map is checked at each chart, on
pure tensors, against a local face sum. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open TensorProduct
open scoped TensorProduct BigOperators
universe u
variable {B S D : Type u} [CommRing B] [CommRing S] [Algebra B S] [CommRing D]
variable {m : ℕ} {E F : Finset (Fin m) → Type u}
  [∀ s, Ring (E s)] [∀ s, Algebra B (E s)]
  [∀ s, AddCommGroup (F s)] [∀ s, Module B (F s)]
variable {Λ : Type u} [Ring Λ] [Algebra B Λ]
variable (β : ∀ s, (S ⊗[B] E s) ≃ₗ[B] F s)
variable (R : StrictRestrictions (B:=B) (E:=E))
variable (read : ∀ s : Intersection m 0, Λ →ₐ[B] E s.val)

abbrev N (n : ℕ) := Slots E (n+1)

variable [Algebra D (S ⊗[B] Λ)] [Algebra D (S ⊗[B] Slots E 0)]
  [∀ n, Module D (S ⊗[B] N (E:=E) n)]
variable (j : (S ⊗[B] Λ) →ₐ[D] (S ⊗[B] Slots E 0))
variable (g₀ : (S ⊗[B] Slots E 0) →ₗ[D] (S ⊗[B] N (E:=E) 0))
variable (g : ∀ n, (S ⊗[B] N (E:=E) n) →ₗ[D] (S ⊗[B] N (E:=E) (n+1)))

def ObservesFaceSums (r' : Restrictions (B:=B) F) : Prop :=
  (∀ a v (s : Intersection m 0), baseSlotsEquiv S β 0 (j (a ⊗ₜ v)) s =
    β s.val (a ⊗ₜ read s v)) ∧
  (∀ a v (s : Intersection m 1), baseSlotsEquiv S β 1 (g₀ (a ⊗ₜ v)) s =
    delta r' 0 (baseSlotsEquiv S β 0 (a ⊗ₜ v)) s) ∧
  (∀ n a v (s : Intersection m (n+2)),
    baseSlotsEquiv S β (n+2) (g n (a ⊗ₜ v)) s =
      delta r' (n+1) (baseSlotsEquiv S β (n+1) (a ⊗ₜ v)) s)

private theorem as_base (n : ℕ) (x : S ⊗[B] Slots E n) :
    baseSlotsEquiv S β n x = baseSlots S (fun s => (β s).toLinearMap) n x :=
  DFunLike.congr_fun (baseSlotsEquiv_eq S β n) x

theorem compatible_cover (r' : Restrictions (B:=B) F)
    (faceMap : ∀ s (i : Face s) (a : S) e, β s (a ⊗ₜ R.edges s i e) =
      r' s i (β (s.erase i.val) (a ⊗ₜ e)))
    (o : ObservesFaceSums β read j g₀ g r') :
    Compatible S (augmentationAlg E read) (delta R.edges 0) (fun n => delta R.edges (n+1)) j g₀ g := by
  have move (n : ℕ) (x : S ⊗[B] Slots E n) :
      baseSlotsEquiv S β (n+1) ((delta R.edges n).lTensor S x) =
        delta r' n (baseSlotsEquiv S β n x) := by
    simp only [as_base]
    exact DFunLike.congr_fun (delta_base S (fun s => (β s).toLinearMap) R.edges r' faceMap n) x
  refine ⟨?_,?_,?_⟩
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a v =>
      apply (baseSlotsEquiv S β 0).injective
      funext s
      have eq := o.1 a v s
      rw [eq, as_base]
      rfl
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a v =>
      apply (baseSlotsEquiv S β 1).injective
      funext s
      rw [move]
      exact o.2.1 a v s
  · intro n x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul a v =>
      apply (baseSlotsEquiv S β (n+2)).injective
      funext s
      rw [move]
      exact o.2.2 n a v s

theorem column_read (r' : Restrictions (B:=B) F)
    (o : ObservesFaceSums β read j g₀ g r')
    (e : Λ) (s : Intersection m 0) :
    baseSlotsEquiv S β 0 (j ((1 : S) ⊗ₜ e)) s = β s.val ((1 : S) ⊗ₜ read s e) :=
  o.1 1 e s

#print axioms column_read

#print axioms compatible_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
