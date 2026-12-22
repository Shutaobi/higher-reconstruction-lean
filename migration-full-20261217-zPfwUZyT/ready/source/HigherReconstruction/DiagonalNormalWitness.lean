import HigherReconstruction.DiagonalNormalHKRHom
import HigherReconstruction.DiagonalNormalRestrictOne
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
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.DiagonalTower HigherReconstruction.DiagonalClasses
open HigherReconstruction.DiagonalEnriched
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

theorem class_iff (x y : cycles (ordinaryHH k I) d) :
    cls (ordinaryHH k I) d x = cls (ordinaryHH k I) d y ↔ ∀ n (m : Cell I n),
      (readLarge (regular (evenBar k I)) d x.val n).val (divided m.word (axis k)) =
      (readLarge (regular (evenBar k I)) d y.val n).val (divided m.word (axis k)) := by
  constructor
  · intro h n m
    rw [← coordinates_cls x n m,← coordinates_cls y n m,h]
  · intro h
    apply (coordinates k I d).injective
    funext n
    apply Subtype.ext
    funext m
    rw [coordinates_cls,coordinates_cls,h]

theorem boundary_iff (x : cycles (ordinaryHH k I) d) :
    x.val ∈ boundaries (ordinaryHH k I) d ↔ ∀ n (m : Cell I n),
      (readLarge (regular (evenBar k I)) d x.val n).val (divided m.word (axis k)) = 0 := by
  have h := (cls_eq x 0).symm.trans (class_iff x 0)
  simpa only [Submodule.coe_zero,sub_zero,map_zero,Pi.zero_apply,LinearMap.zero_apply] using h

theorem exact_words (w : WordArray (regular (evenBar k I)) d)
    (h : ∀ n (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I),
      (∀ i, v i ∈ (evenBar k I).G (e i)) → faceTest d (w n).val e v = 0) :
    (representative w h).val ∈ boundaries (ordinaryHH k I) d ↔ 
      ∀ n, restrictOne _ d n (w n) = 0 := by
  rw [boundary_iff]
  change (∀ n (m : Cell I n),
    (readLarge _ _ ((readLarge (regular (evenBar k I)) d).symm w) n).val _ = 0) ↔ _
  rw [LinearEquiv.apply_symm_apply]
  constructor
  · intro hz n
    apply Subtype.ext
    funext m
    rw [restrictOne_at,hz];rfl
  · intro hz n m;rw [← restrictOne_at,hz];rfl

theorem exists_words (a : CellArray (regular (evenBar k I)) I d) :
    ∃ w : WordArray (regular (evenBar k I)) d,
      (∀ n (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I),
        (∀ i, v i ∈ (evenBar k I).G (e i)) → faceTest d (w n).val e v = 0) ∧
      (∀ n, restrictOne _ d n (w n) = a n) := by
  obtain ⟨u,rfl⟩ := (coordinates k I d).surjective a
  obtain ⟨x,rfl⟩ := (exacts (ordinaryHH k I) d).mkQ_surjective u
  refine ⟨readLarge (regular (evenBar k I)) d x.val,?_,?_⟩
  · apply (closed_words _).mp
    rw [LinearEquiv.symm_apply_apply]
    exact x.property
  · intro n
    apply Subtype.ext
    funext m
    rw [restrictOne_at,coordinates_cls]

#print axioms class_iff
#print axioms boundary_iff
#print axioms exact_words
#print axioms exists_words
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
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
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.DiagonalClasses
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

/-- Turn any *specified* homogeneous cocycle family into its actual
inverse formula by checking the concrete cell values. This avoids any
projective choice in the resulting class, including in infinite arity. -/
theorem coordinates_inverse (a : CellArray (regular (evenBar k I)) I d)
    (w : WordArray (regular (evenBar k I)) d)
    (h : ∀ n (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I),
      (∀ i, v i ∈ (evenBar k I).G (e i)) → faceTest d (w n).val e v = 0)
    (hw : ∀ n, restrictOne _ d n (w n) = a n) :
    (coordinates k I d).symm a = cls (ordinaryHH k I) d (representative w h) := by
  apply (coordinates k I d).injective
  rw [LinearEquiv.apply_symm_apply]
  funext n
  apply Subtype.ext
  funext m
  rw [coordinates_word,← hw,restrictOne_at]

/-- Neither direction changes the resolution length, so support in any
set of arities (including a tail) is detected coefficientwise. -/
theorem coordinates_support (x : cycles (ordinaryHH k I) d) (s : Set ℕ)
    (hs : ∀ n, n ∉ s → readLarge (regular (evenBar k I)) d x.val n = 0) :
    ∀ n, n ∉ s → coordinates k I d (cls (ordinaryHH k I) d x) n = 0 := by
  intro n hn
  apply Subtype.ext
  funext m
  rw [coordinates_cls,hs n hn]
  rfl

#print axioms coordinates_inverse
#print axioms coordinates_support
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
