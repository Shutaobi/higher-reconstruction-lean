import HigherReconstruction.CompletedBarBirthLimit
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel

/-!
## Compatible coordinates for split finite-dimensional towers

Choose a basis for the first stage and a basis for each successive kernel.
Each next stage is a split extension by that kernel, and all old coordinates
are retained by transition. Tensor these compatible coordinate families
with a second tower. In the inverse limit an individual coordinate is a
compatible sequence in the second factor, not a finite-support sequence.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarSplitCoordinates

open HigherReconstruction.CompletedBarBirthLimit LinearMap
open scoped TensorProduct

universe u v w

section Indices

variable (K : ℕ → Type v)

abbrev Index := Sigma K
abbrev birth : Index K → ℕ := Sigma.fst
abbrev At (n : ℕ) := Seen (birth K) n

def at0 : At K 0 ≃ K 0 where
  toFun x := cast (congrArg K (Nat.eq_zero_of_le_zero x.property)) x.val.2
  invFun x := ⟨⟨0, x⟩, le_rfl⟩
  left_inv := by
    rintro ⟨⟨i, a⟩, h⟩
    have e : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rfl
  right_inv _ := rfl

def atStep (n : ℕ) : At K (n + 1) ≃ At K n ⊕ K (n + 1) where
  toFun x := if h : x.val.1 ≤ n then .inl ⟨x.val, h⟩ else
    .inr (cast (congrArg K (le_antisymm (show x.val.1 ≤ n + 1 from x.property)
      (by omega))) x.val.2)
  invFun
    | .inl x => embed (birth K) (Nat.le_succ n) x
    | .inr x => ⟨⟨n + 1, x⟩, le_rfl⟩
  left_inv := by
    rintro ⟨⟨i, a⟩, h⟩
    by_cases hi : i ≤ n
    · simp [hi, embed]
    · have e : i = n + 1 := by
        change i ≤ n + 1 at h
        omega
      subst i
      simp [hi]
  right_inv := by
    rintro (x | x)
    · have h := x.property
      exact dif_pos h
    · simp

theorem atStep_old (n : ℕ) (a : At K n) :
    atStep K n (embed (birth K) (Nat.le_succ n) a) = .inl a := by
  change (if h : a.val.1 ≤ n then Sum.inl (⟨a.val, h⟩ : At K n) else _) = _
  rw [dif_pos a.property]

def atFin (n : ℕ) : At K n ≃ Σ i : Fin (n + 1), K i.val where
  toFun a := ⟨⟨a.val.1, Nat.lt_succ_of_le a.property⟩, a.val.2⟩
  invFun a := ⟨⟨a.1.val, a.2⟩, Nat.le_of_lt_succ a.1.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance atFinite [∀ j, Finite (K j)] (i : ℕ) : Finite (At K i) := by
  classical
  letI (j : ℕ) : Fintype (K j) := Fintype.ofFinite (K j)
  exact Finite.of_equiv _ (atFin K i).symm

end Indices

section Split

variable {k : Type u} [CommRing k] {E F : Type v}
  [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

/-- Explicit linear decomposition along a chosen section. -/
def splitLinear (p : E →ₗ[k] F) (s : F →ₗ[k] E) (hs : ∀ x, p (s x) = x) :
    E ≃ₗ[k] F × ker p where
  toFun x := (p x, ⟨x - s (p x), by
    change p (x - s (p x)) = 0
    rw [map_sub, hs, sub_self]⟩)
  invFun x := s x.1 + x.2.val
  left_inv x := by
    change s (p x) + (x - s (p x)) = x
    exact add_sub_cancel _ _
  right_inv x := by
    have h : p (s x.1 + x.2.val) = x.1 := by
      rw [map_add, hs, show p x.2.val = 0 from x.2.property, add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change s x.1 + x.2.val - s (p (s x.1 + x.2.val)) = x.2.val
      rw [h]
      abel
  map_add' x y := by
    apply Prod.ext
    · exact map_add p x y
    · apply Subtype.ext
      change x + y - s (p (x + y)) = (x - s (p x)) + (y - s (p y))
      rw [map_add, map_add]
      abel
  map_smul' r x := by
    apply Prod.ext
    · exact map_smul p r x
    · apply Subtype.ext
      change r • x - s (p (r • x)) = r • (x - s (p x))
      rw [map_smul, map_smul, smul_sub]

end Split

section Towers

variable {k : Type u} [Field k]
variable {E : ℕ → Type v} [∀ n, AddCommGroup (E n)] [∀ n, Module k (E n)]
variable (p : ∀ n, E (n + 1) →ₗ[k] E n)

def newSpace : ℕ → Type v
  | 0 => E 0
  | n + 1 => ker (p n)

instance newAdd (n : ℕ) : AddCommGroup (newSpace p n) := by
  cases n <;> unfold newSpace <;> infer_instance

instance newMod (n : ℕ) : Module k (newSpace p n) := by
  cases n <;> unfold newSpace <;> infer_instance

variable [∀ n, FiniteDimensional k (E n)]

instance newFinite (n : ℕ) : FiniteDimensional k (newSpace p n) := by
  cases n <;> unfold newSpace <;> infer_instance

abbrev NewIndex (n : ℕ) := Module.Free.ChooseBasisIndex k (newSpace p n)

instance newIndexFinite (n : ℕ) : Finite (NewIndex p n) :=
  Module.Finite.finite_basis (Module.Free.chooseBasis k (newSpace p n))

def newBasis (n : ℕ) : newSpace p n ≃ₗ[k] (NewIndex p n → k) :=
  (Module.Free.chooseBasis k (newSpace p n)).equivFun

abbrev Labels := Index (NewIndex p)
abbrev Visible (n : ℕ) := At (NewIndex p) n

variable (onto : ∀ n, Function.Surjective (p n))

def sectionMap (n : ℕ) : E n →ₗ[k] E (n + 1) :=
  Classical.choose ((p n).exists_rightInverse_of_surjective (range_eq_top.mpr (onto n)))

omit [∀ n, FiniteDimensional k (E n)] in
theorem sectionMap_id (n : ℕ) (x : E n) : p n (sectionMap p onto n x) = x :=
  DFunLike.congr_fun
    (Classical.choose_spec ((p n).exists_rightInverse_of_surjective (range_eq_top.mpr (onto n)))) x

def piReindex {C D : Type*} (e : D ≃ C) : (C → k) ≃ₗ[k] (D → k) where
  toFun f d := f (e d)
  invFun f c := f (e.symm c)
  left_inv f := by funext c; simp
  right_inv f := by funext d; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def joinCoords (n : ℕ) :
    ((Visible p n → k) × (NewIndex p (n + 1) → k)) ≃ₗ[k] (Visible p (n + 1) → k) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm ≪≫ₗ
    piReindex (atStep (NewIndex p) n)

omit [∀ n, FiniteDimensional k (E n)] in
theorem join_old (n : ℕ) (f : Visible p n → k) (g : NewIndex p (n + 1) → k)
    (c : Visible p n) :
    joinCoords p n (f, g) (embed (birth (NewIndex p)) (Nat.le_succ n) c) = f c := by
  change ((LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm (f, g))
    (atStep (NewIndex p) n (embed (birth (NewIndex p)) (Nat.le_succ n) c)) = f c
  rw [atStep_old]
  rfl

def coordinates : ∀ n, E n ≃ₗ[k] (Visible p n → k)
  | 0 => newBasis p 0 ≪≫ₗ piReindex (at0 (NewIndex p))
  | n + 1 => splitLinear (p n) (sectionMap p onto n) (sectionMap_id p onto n) ≪≫ₗ
    LinearEquiv.prodCongr (coordinates n) (newBasis p (n + 1)) ≪≫ₗ joinCoords p n

theorem coordinates_old (n : ℕ) (x : E (n + 1)) (c : Visible p n) :
    coordinates p onto (n + 1) x (embed (birth (NewIndex p)) (Nat.le_succ n) c) =
      coordinates p onto n (p n x) c := by
  change joinCoords p n (coordinates p onto n (p n x),
    newBasis p (n + 1) ⟨x - sectionMap p onto n (p n x), _⟩)
    (embed (birth (NewIndex p)) (Nat.le_succ n) c) = _
  exact join_old p n _ _ _

variable {Y : ℕ → Type w} [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
variable (d : ∀ n, Y (n + 1) →ₗ[k] Y n)

def tensorCoord (n : ℕ) : E n ⊗[k] Y n ≃ₗ[k] (Visible p n → Y n) := by
  classical
  letI : Fintype (Visible p n) := Fintype.ofFinite _
  exact TensorProduct.congr (coordinates p onto n) (LinearEquiv.refl k (Y n)) ≪≫ₗ
    TensorProduct.comm k _ _ ≪≫ₗ TensorProduct.piScalarRight k k (Y n) (Visible p n)

@[simp] theorem tensorCoord_tmul (n : ℕ) (x : E n) (y : Y n) (c : Visible p n) :
    tensorCoord p onto n (x ⊗ₜ[k] y) c = coordinates p onto n x c • y := by
  simp [tensorCoord]

theorem tensorCoord_right (n : ℕ) (a : Y n →ₗ[k] Y n) (t : E n ⊗[k] Y n)
    (c : Visible p n) :
    tensorCoord p onto n (a.lTensor (E n) t) c = a (tensorCoord p onto n t c) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

def tensorDown (n : ℕ) : E (n + 1) ⊗[k] Y (n + 1) →ₗ[k] E n ⊗[k] Y n :=
  TensorProduct.map (p n) (d n)

theorem tensorCoord_down (n : ℕ) (t : E (n + 1) ⊗[k] Y (n + 1)) (c : Visible p n) :
    tensorCoord p onto n (tensorDown p d n t) c =
      d n (tensorCoord p onto (n + 1) t (embed (birth (NewIndex p)) (Nat.le_succ n) c)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tensorDown, coordinates_old]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

abbrev TensorSeq := sequences (k := k) (Y := fun i => E i ⊗[k] Y i) (tensorDown p d)

def tensorLimitArrays : ↥(TensorSeq p d) ≃ₗ[k] ↥(arrays (k := k) d (birth (NewIndex p))) where
  toFun x := ⟨fun n => tensorCoord p onto n (x.val n), by
    intro n c
    change d n (tensorCoord p onto (n + 1) (x.val (n + 1)) _) =
      tensorCoord p onto n (x.val n) c
    rw [← tensorCoord_down p onto d, x.property n]⟩
  invFun x := ⟨fun n => (tensorCoord p onto n).symm (x.val n), by
    intro n
    change tensorDown p d n ((tensorCoord p onto (n + 1)).symm (x.val (n + 1))) =
      (tensorCoord p onto n).symm (x.val n)
    apply (tensorCoord p onto n).injective
    funext c
    rw [tensorCoord_down, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact x.property n c⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact (tensorCoord p onto n).symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    funext n
    exact (tensorCoord p onto n).apply_symm_apply _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    funext n
    exact map_smul (tensorCoord p onto n) c (x.val n)

def tensorLimitProduct : ↥(TensorSeq p d) ≃ₗ[k] (Labels p → ↥(sequences (k := k) d)) :=
  tensorLimitArrays p onto d ≪≫ₗ exchange d (birth (NewIndex p))

theorem tensorLimitProduct_seen (x : TensorSeq p d) (n : ℕ) (c : Visible p n) :
    ((tensorLimitProduct p onto d x) c.val).val n = tensorCoord p onto n (x.val n) c :=
  exchange_seen d (birth (NewIndex p)) (tensorLimitArrays p onto d x) n c

@[simp] theorem tensorLimitProduct_symm (x : Labels p → ↥(sequences (k := k) d)) (n : ℕ) :
    ((tensorLimitProduct p onto d).symm x).val n =
      (tensorCoord p onto n).symm (fun c => (x c.val).val n) := rfl

end Towers

#print axioms splitLinear
#print axioms coordinates_old
#print axioms tensorCoord_right
#print axioms tensorCoord_down
#print axioms tensorLimitArrays
#print axioms tensorLimitProduct
#print axioms tensorLimitProduct_seen

end HigherReconstruction.CompletedBarSplitCoordinates
