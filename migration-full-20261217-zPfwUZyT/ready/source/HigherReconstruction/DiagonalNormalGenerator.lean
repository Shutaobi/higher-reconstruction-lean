import HigherReconstruction.DiagonalNormalHomRestriction
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open Small
variable {I : Type} [Fintype I]

def wordFunction (N : Bimodule P Y) (n : ℕ) (d : ℤ) :
    Submodule k (Word k A n →ₗ[k] Y) where
  carrier := {f | ∀ ⦃e : Fin n → ℤ⦄ ⦃v : Fin n → A⦄, (∀ i, v i ∈ P.G (e i)) →
    f (letterTensor v) ∈ N.G (d+width e)}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun hf hg _ _ h => Submodule.add_mem _ (hf h) (hg h)
  smul_mem' := fun s _ hf _ _ h => Submodule.smul_mem _ s (hf h)

def cellFunction (N : Bimodule P Y) (I : Type) [Fintype I] (n : ℕ) (d : ℤ) :
    Submodule k (Cell I n → Y) where
  carrier := {f | ∀ m, f m ∈ N.G (d+(m.count none:ℤ))}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hf hg m => Submodule.add_mem _ (hf m) (hg m)
  smul_mem' := fun s _ hf m => Submodule.smul_mem _ s (hf m)

def getWords (N : Bimodule P Y) (n : ℕ) (d : ℤ) :
    hom (large P n) N d →ₗ[k] wordFunction N n d where
  toFun f := ⟨f.val.comp (outerSlot 1 1),by
    intro e v hv
    have h : EMap (large P n) N d f.val := f.property
    exact h.deg (x:=term 1 v 1) (p:=width e) (P.atom P.unit hv P.unit (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def getCells (N : Bimodule P Y) (I : Type) [Fintype I] (n : ℕ) (d : ℤ) :
    hom (little P I n) N d →ₗ[k] cellFunction N I n d where
  toFun f := ⟨fun m => f.val (single m 1 1),by
    intro m
    have h : EMap (little P I n) N d f.val := f.property
    exact h.deg (x:=single m 1 1) (p:=(m.count none:ℤ)) (single_grade P m P.unit P.unit (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem word_reconstruct (N : Bimodule P Y) (n : ℕ) (d : ℤ) :
    Function.Bijective (getWords N n d) := by
  constructor
  · intro f g e
    apply Subtype.ext
    exact (largeFrame P n).hom_ext f.property g.property fun w =>
      LinearMap.congr_fun (congrArg Subtype.val e) w
  · intro f
    have a : (largeFrame P n).Formula d N (pad N d f.val) f.val := large_formula N d f.val
    have b : EMap (large P n) N d (pad N d f.val) := by
      apply a.graded
      rintro _ _ ⟨e,v,hv,rfl,rfl⟩
      exact f.property hv
    exact ⟨⟨_,b⟩,Subtype.ext (LinearMap.ext (fun w => a.unit w))⟩

theorem cell_reconstruct (N : Bimodule P Y) (I : Type) [Fintype I] (n : ℕ) (d : ℤ) :
    Function.Bijective (getCells N I n d) := by
  constructor
  · intro f g e
    apply Subtype.ext
    exact (littleFrame P I n).hom_ext f.property g.property fun m =>
      congrFun (congrArg Subtype.val e) m
  · intro f
    have a : (littleFrame P I n).Formula d N (padCell N d f.val) f.val := little_formula N d f.val
    have b : EMap (little P I n) N d (padCell N d f.val) := by
      apply a.graded
      rintro _ m rfl
      exact f.property m
    exact ⟨⟨_,b⟩,Subtype.ext (funext (fun m => a.unit m))⟩

def words (N : Bimodule P Y) (n : ℕ) (d : ℤ) :
    hom (large P n) N d ≃ₗ[k] wordFunction N n d :=
  LinearEquiv.ofBijective _ (word_reconstruct N n d)

def cells (N : Bimodule P Y) (I : Type) [Fintype I] (n : ℕ) (d : ℤ) :
    hom (little P I n) N d ≃ₗ[k] cellFunction N I n d :=
  LinearEquiv.ofBijective _ (cell_reconstruct N I n d)

theorem words_at {N : Bimodule P Y} (f : hom (large P n) N d) (w : Word k A n) :
    (words N n d f).val w = f.val (outer 1 w 1) := rfl

theorem cells_at {N : Bimodule P Y} (f : hom (little P I n) N d) (m : Cell I n) :
    (cells N I n d f).val m = f.val (single m 1 1) := rfl

#print axioms word_reconstruct
#print axioms cell_reconstruct
#print axioms words
#print axioms cells
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
