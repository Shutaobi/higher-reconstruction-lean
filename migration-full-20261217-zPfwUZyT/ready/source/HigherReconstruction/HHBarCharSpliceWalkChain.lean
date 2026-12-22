import HigherReconstruction.HHBarCharProbes
import HigherReconstruction.HHBarCharSpliceWalkFaces

/-! This identity is prior to testing by any Hochschild cocycle.
Every path, including the two mixed directions, has exactly the
required constant, unary twist, front, and back terms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
    (J : Gauge.Lift W E t)
set_option maxHeartbeats 850000


theorem walk_chain (i : Bool) (w : Path k A) :
    bd D (walk J i w) =
      face J false i w + leading J w + trailing J i w +
      t • (face J true i w - flux J i w) := by
  induction w generalizing i with
  | nil =>
    rw [walk,node_d,face,leading,trailing,face,flux,walk,stop,node_parity,
      zero_add,zero_add,zero_add,zero_sub,smul_neg,neg_smul]
  | cons m w ih =>
    rcases m with ⟨a,j⟩
    have h := eq_sub_of_add_eq (flux_cons J i a j w)
    rw [walk,bd_mix D (node_grade J i).1 a (walk_long J j w),node_d,node_parity,node_aug,
      E.theta,E.leftUnit,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,h,ih j,
      trailing_cons,leading,face,face]
    simp only [Bool.false_eq_true,↓reduceIte,parityX,map_add,map_smul,map_sub,
      neg_smul,smul_add,smul_sub,smul_neg,smul_zero]
    abel

theorem test_face (i : Bool) (s : Bool) (w : Path k A) (F : Co k A) :
    F (face J s i w) = inside W s i (fun u => F (walk J i u)) w := by
  induction w generalizing i F with
  | nil => rw [face,inside,map_zero]
  | cons m w ih =>
    rcases m with ⟨a,j⟩
    have h := ih j (F.comp (mix D (node J i) (parityX g a)))
    simp only [LinearMap.comp_apply] at h
    rw [face,Prism.inside_cons,map_add,map_add,map_neg,h]
    simp only [walk]
    cases s with
    | true => simp
    | false =>
      cases w with
      | nil => simp [leading]
      | cons n w =>
        rcases n with ⟨b,l⟩
        simp only [Bool.false_eq_true,↓reduceIte,leading,slide₂,walk]

#print axioms walk_chain
#print axioms test_face
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
