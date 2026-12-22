import HigherReconstruction.DiagonalStrictPower

/-! # A splitting on the unary complex, not an algebra retraction -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)

structure Splitting (f : StrictDG D E) where
  G : L k B →ₗ[k] L k A
  K : L k B →ₗ[k] L k B
  gradeG : ∀ {p} {x}, Grade h p x → Grade g p (G x)
  gradeK : ∀ {p} {x}, Grade h p x → Grade h (p-1) (K x)
  retr : ∀ x, G (f.f x) = x
  vanish : ∀ x, K (f.f x) = 0
  hom : ∀ x, E.d (K x) + K (E.d x) = f.f (G x) - x

namespace Splitting
variable {f : StrictDG D E} (S : Splitting f)

def Q : L k B →ₗ[k] L k B := f.f.comp S.G

theorem gradeQ {x : L k B} (hx : Grade h p x) : Grade h p (S.Q x) :=
  f.grade (S.gradeG hx)

theorem chainQ (x : L k B) : E.d (S.Q x) = S.Q (E.d x) := by
  have a := congrArg E.d (S.hom x)
  have b := S.hom (E.d x)
  rw [map_add,E.sq,zero_add,map_sub] at a
  rw [E.sq,map_zero,add_zero] at b
  exact sub_left_injective (a.symm.trans b)

theorem thetaQ (x : L k B) : θ h 1 (S.Q x) = S.Q (θ h 1 x) := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis i => rw [theta_grade _ (S.gradeQ (atom_grade h i)),theta_grade _ (atom_grade h i),map_smul]

theorem thetaK (x : L k B) : θ h 1 (S.K x) = -S.K (θ h 1 x) := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,neg_add]
  | smul c i ih => simp only [map_smul,ih,smul_neg]
  | basis i =>
    rw [theta_grade _ (S.gradeK (atom_grade h i)),theta_grade _ (atom_grade h i),map_smul,
      one_mul,one_mul,sub_add_cancel,← neg_sign,neg_smul,neg_neg]

theorem projection (x : V k B) :
    diagonal f.f (diagonal S.G x) = diagonal S.Q x :=
  AlgHom.congr_fun (diagonal_comp S.G f.f) x

theorem retract (x : V k A) :
    diagonal S.G (diagonal f.f x) = x := by
  change ((diagonal S.G).comp (diagonal f.f)) x = _
  rw [diagonal_comp,show S.G.comp f.f = LinearMap.id from LinearMap.ext S.retr,diagonal_id]
  rfl

#print axioms chainQ
#print axioms thetaK
#print axioms retract
end Splitting
end StrictDG
end HigherReconstruction.Characteristic
end
