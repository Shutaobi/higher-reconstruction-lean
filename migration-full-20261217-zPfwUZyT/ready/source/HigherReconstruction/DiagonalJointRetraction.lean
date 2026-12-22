import HigherReconstruction.DiagonalJointTransport
import HigherReconstruction.DiagonalJointPack

/-!
# The tensor trick: exact requirements for a retracted bar arrow

Only a filtered homotopy for the underlying tensor powers is required.
There is no assumption that the projection preserves products or that
any homotopy on the full Hochschild complex exists.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
open Arity
variable {F : BarArrow X Y}

def Filtered (D : Words k A →ₗ[k] Words k B) : Prop :=
  ∀ {n : ℕ} {x}, x ∈ Short k A n → D x ∈ Short k B n

def Graded₀ (g : A → ℤ) (h : B → ℤ) (D : Words k A →ₗ[k] Words k B) : Prop :=
  ∀ {i : ℤ} {x}, x ∈ Homogeneous k g i → D x ∈ Homogeneous k h i

def letterMap (D : Words k A →ₗ[k] Words k B) : Prop :=
  ∀ x, letter (corestrict (D x)) = D (letter (corestrict x))

structure Contraction (F : BarArrow X Y) where
  G : Words k B →ₗ[k] Words k A
  H : Op k B
  retract : ∀ x, G (F.f x) = x
  annihilate : ∀ x, H (F.f x) = 0
  coal : BarMarked.Coal F.f
  gradeF : Graded₀ g h F.f
  gradeG : Graded₀ h g G
  gradeH : Shift h h (-1) H
  letterF : letterMap F.f
  letterG : letterMap G
  letterH : letterMap H
  shortX : Filtered X.b
  shortY : Filtered Y.b
  shortF : Filtered F.f
  shortG : Filtered G
  shortH : Filtered H
  hom : ∀ x, letter (corestrict x) = x → Y.b (H x) + H (Y.b x) = x - F.f (G x)
  hom_filter : ∀ {n : ℕ} {x}, x ∈ Short k B (n+1) →
    Y.b (H x) + H (Y.b x) - (x - F.f (G x)) ∈ Short k B n

namespace Contraction
variable (L : Contraction F)
variable {n : ℕ} {a : Op k A} {b : Op k B}

include L

theorem inj : Function.Injective F.f := fun x y e =>
  (L.retract x).symm.trans ((congrArg L.G e).trans (L.retract y))

theorem sign_arrow (p : ℤ) :
    (signOp h p).comp F.f = F.f.comp (signOp g p) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,signOp_grade _ (L.gradeF (word_grade _ w)),
    LinearMap.comp_apply,signOp_word,map_smul]

theorem relative_pre (hb : Form h p b) :
    Relative F.f (F.f.comp (signOp g p)) (b.comp F.f) := by
  unfold Relative
  rw [← LinearMap.comp_assoc,hb.2,LinearMap.comp_assoc,L.coal,← LinearMap.comp_assoc]
  simp only [LinearMap.add_comp,← TensorProduct.map_comp,LinearMap.id_comp,L.sign_arrow]

theorem relative_post (ha : Form g p a) :
    Relative F.f (F.f.comp (signOp g p)) (F.f.comp a) := by
  unfold Relative
  rw [← LinearMap.comp_assoc,L.coal,LinearMap.comp_assoc,ha.2,← LinearMap.comp_assoc]
  simp only [LinearMap.comp_add,← TensorProduct.map_comp,LinearMap.comp_id]

theorem joint_iff (ha : Form g p a) (hb : Form h p b) :
    F.Joint a b ↔ ∀ x, corestrict (b (F.f x)) = corestrict (F.f (a x)) := by
  refine ⟨fun j x => congrArg corestrict (j x),fun j => ?_⟩
  have eq := (L.relative_pre hb).ext (L.relative_post ha) F.unit
    (by rw [LinearMap.comp_apply,signOp_one,F.unit]) (LinearMap.ext j)
  exact fun x => LinearMap.congr_fun eq x

theorem extend : F.Extend := by
  intro p a ha
  have s : Shift h h p (F.f.comp (a.comp L.G)) :=
    fun {_ _} hx => L.gradeF (ha.grade (L.gradeG hx))
  refine ⟨Arity.lift h p _,lift_form s,(L.joint_iff ha (lift_form s)).mpr ?_⟩
  intro x
  rw [lift_read,LinearMap.comp_apply,LinearMap.comp_apply,L.retract]

#print axioms joint_iff
#print axioms extend
end Contraction
end BarArrow
end HigherReconstruction.Characteristic
end
