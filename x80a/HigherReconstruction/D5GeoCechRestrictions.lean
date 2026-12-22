import HigherReconstruction.D5GeoCechFiniteCover
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Localization.Defs

/-! Actual ordered restriction sums. Each nondegenerate face is obtained by
erasing one index, with sign given by the number of preceding indices. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators TensorProduct
open TensorProduct
universe u
variable {B : Type u} [CommRing B] {m : ℕ}
abbrev Face (s : Finset (Fin m)) := {i : Fin m // i ∈ s}
def face {n : ℕ} (s : Intersection m (n+1)) (i : Face s.val) : Intersection m n :=
  ⟨s.val.erase i.val, by
    have h := Finset.card_erase_of_mem i.property
    rw [s.property] at h
    omega⟩
def sign (s : Finset (Fin m)) (i : Fin m) : ℤ :=
  (-1) ^ (s.filter (fun j => j < i)).card

variable {E : Finset (Fin m) → Type u} [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]
variable {F : Finset (Fin m) → Type u} [∀ s, AddCommGroup (F s)] [∀ s, Module B (F s)]

abbrev Slots (E : Finset (Fin m) → Type u) (n : ℕ) :=
  ∀ s : Intersection m n, E s.val

abbrev Restrictions (E : Finset (Fin m) → Type u) [∀ s, AddCommGroup (E s)]
    [∀ s, Module B (E s)] :=
  ∀ (s : Finset (Fin m)) (i : Face s), E (s.erase i.val) →ₗ[B] E s

def delta (r : Restrictions (B:=B) E) (n : ℕ) : Slots E n →ₗ[B] Slots E (n+1) where
  toFun x s := ∑ i : Face s.val, sign s.val i.val • r s.val i (x (face s i))
  map_add' x y := by
    funext s
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext s
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact SMulCommClass.smul_comm _ _ _

theorem delta_apply (r : Restrictions (B:=B) E) (n : ℕ) (x : Slots E n)
    (s : Intersection m (n+1)) :
    delta r n x s = ∑ i : Face s.val, sign s.val i.val • r s.val i (x (face s i)) := rfl

variable (A : Type u) [AddCommGroup A] [Module B A]
  (β : ∀ s, A ⊗[B] E s →ₗ[B] F s)

def baseSlots (n : ℕ) : A ⊗[B] Slots E n →ₗ[B] Slots F n :=
  LinearMap.pi fun s => (β s.val).comp ((LinearMap.proj s : Slots E n →ₗ[B] E s.val).lTensor A)

theorem baseSlots_tmul (n : ℕ) (a : A) (e : Slots E n) (s : Intersection m n) :
    baseSlots A β n (a ⊗ₜ e) s = β s.val (a ⊗ₜ e s) := rfl

def baseSlotsEquiv (β : ∀ s, (A ⊗[B] E s) ≃ₗ[B] F s) (n : ℕ) :
    (A ⊗[B] Slots E n) ≃ₗ[B] Slots F n :=
  (TensorProduct.piRight B B A (fun s : Intersection m n => E s.val)).trans
    (LinearEquiv.piCongrRight fun s : Intersection m n => β s.val)

theorem baseSlotsEquiv_eq (β : ∀ s, (A ⊗[B] E s) ≃ₗ[B] F s) (n : ℕ) :
    (baseSlotsEquiv A β n).toLinearMap = baseSlots A (fun s => (β s).toLinearMap) n := by
  apply TensorProduct.ext'
  intro a x
  ext s
  rfl

#print axioms baseSlotsEquiv_eq

theorem delta_base (r : Restrictions (B:=B) E) (r' : Restrictions (B:=B) F)
    (h : ∀ s (i : Face s) (a : A) e, β s (a ⊗ₜ r s i e) =
      r' s i (β (s.erase i.val) (a ⊗ₜ e))) (n : ℕ) :
    (baseSlots A β (n+1)).comp ((delta r n).lTensor A) =
       (delta r' n).comp (baseSlots A β n) := by
  apply TensorProduct.ext'
  intro a x
  ext s
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, baseSlots_tmul, delta_apply]
  rw [TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hz := map_zsmul (TensorProduct.mk B A (E s.val) a) (sign s.val i.val) (r s.val i (x (face s i)))
  change a ⊗ₜ[B] (_ • _) = _ • (a ⊗ₜ[B] _) at hz
  rw [hz, map_zsmul, h]
  rfl

variable {Λ : Type u} [AddCommGroup Λ] [Module B Λ]

def augmentation (read : ∀ s : Intersection m 0, Λ →ₗ[B] E s.val) :
    Λ →ₗ[B] Slots E 0 := LinearMap.pi read

theorem augmentation_base (read : ∀ s : Intersection m 0, Λ →ₗ[B] E s.val)
    (read' : ∀ s : Intersection m 0, A ⊗[B] Λ →ₗ[B] F s.val)
    (h : ∀ s a v, β s.val (a ⊗ₜ read s v) = read' s (a ⊗ₜ v)) :
    (baseSlots A β 0).comp ((augmentation read).lTensor A) = augmentation read' := by
  apply TensorProduct.ext'
  intro a v
  ext s
  exact h s a v

theorem twoSigns (s : Intersection m 1) :
    ∑ i : Face s.val, sign s.val i.val = 0 := by
  classical
  have h : s.val.card = 2 := s.property
  obtain ⟨a,b,hab,e⟩ := Finset.card_eq_two.mp h
  change (∑ i ∈ s.val.attach, sign s.val i.val) = 0
  rw [Finset.sum_attach, e]
  rcases lt_or_gt_of_ne hab with r | r
  · have nr : ¬ b < a := not_lt.mpr (le_of_lt r)
    simp [Finset.sum_pair hab, sign, Finset.filter_insert, Finset.filter_singleton, r, nr]
  · have nr : ¬ a < b := not_lt.mpr (le_of_lt r)
    simp [Finset.sum_pair hab, sign, Finset.filter_insert, Finset.filter_singleton, r, nr]

theorem delta_aug_zero (r : Restrictions (B:=B) E)
    (read : ∀ s : Intersection m 0, Λ →ₗ[B] E s.val)
    (glue : ∀ (s : Intersection m 1) (v : Λ), ∃ z : E s.val,
      ∀ i : Face s.val, r s.val i (read (face s i) v) = z)
    : (delta r 0).comp (augmentation read) = 0 := by
  ext v s
  obtain ⟨z,hz⟩ := glue s v
  change (∑ i : Face s.val, sign s.val i.val • r s.val i (read (face s i) v)) = 0
  simp_rw [hz]
  rw [← Finset.sum_smul, twoSigns, zero_smul]

section RingSlots
variable {Γ : Type u} [Ring Γ] [Algebra B Γ]
  (G : Finset (Fin m) → Type u) [∀ s, Ring (G s)] [∀ s, Algebra B (G s)]

def augmentationAlg (read : ∀ s : Intersection m 0, Γ →ₐ[B] G s.val) :
    Γ →ₐ[B] Slots G 0 where
  toFun x s := read s x
  map_zero' := funext fun s => map_zero (read s)
  map_one' := funext fun s => map_one (read s)
  map_add' x y := funext fun s => map_add (read s) x y
  map_mul' x y := funext fun s => map_mul (read s) x y
  commutes' a := funext fun s => (read s).commutes a

theorem augmentation_column (read : ∀ s : Intersection m 0, Γ →ₐ[B] G s.val)
    (e : Γ) (he : e * e = e) (s : Intersection m 0) :
    (augmentationAlg G read e s) * (augmentationAlg G read e s) = augmentationAlg G read e s :=
  calc read s e * read s e = read s (e * e) := (map_mul (read s) e e).symm
       _ = read s e := congrArg (read s) he

theorem coordinate_natural {S T S' T' : Type u}
    [Ring S] [Ring T] [Ring S'] [Ring T']
    [Algebra B S] [Algebra B T] [Algebra B S'] [Algebra B T']
    (f : S →ₐ[B] T) (f' : S' →ₐ[B] T')
    (a : S →ₐ[B] S') (b : T →ₐ[B] T')
    (grid : ∀ x, b (f x) = f' (a x)) (u : Tˣ) (x : S) :
    b ((u : T) * f x * (↑(u⁻¹) : T)) =
      (b (u : T)) * f' (a x) * b (↑(u⁻¹) : T) := by
  rw [map_mul, map_mul, grid]

theorem localization_natural {S U T V : Type u}
    [CommRing S] [CommRing U] [CommRing T] [CommRing V]
    (M : Submonoid S) [Algebra S U] [IsLocalization M U]
    (r : U →+* T) (r' : U →+* V) (b : T →+* V)
    (h : ∀ x : S, b (r (algebraMap S U x)) = r' (algebraMap S U x)) :
    b.comp r = r' :=
  IsLocalization.ringHom_ext M (RingHom.ext h)

#print axioms localization_natural

#print axioms coordinate_natural

#print axioms augmentation_column
end RingSlots

#print axioms delta_aug_zero

#print axioms augmentation_base

#print axioms delta_base
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
