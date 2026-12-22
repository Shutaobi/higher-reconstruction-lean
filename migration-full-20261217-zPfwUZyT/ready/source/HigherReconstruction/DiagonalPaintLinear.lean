import HigherReconstruction.DiagonalWalkDegree
import HigherReconstruction.DiagonalCrossPair

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


/-- A path-valued argument occurs in one slot. -/
structure Lin (f : L k A → L k A) : Prop where
  add : ∀ a b, f (a+b) = f a + f b
  smul : ∀ s : k, ∀ a, f (s • a) = s • f a

variable {f h : L k A → L k A}
theorem Lin.zero : Lin (fun _ : L k A => (0 : L k A)) :=
  ⟨fun _ _ => (zero_add _).symm, fun _ _ => (smul_zero _).symm⟩

theorem Lin.plus (H : Lin f) (J : Lin h) : Lin (fun a => f a + h a) := by
  constructor
  · intro a b
    rw [H.add,J.add,add_add_add_comm]
  · intro s a
    rw [H.smul,J.smul,smul_add]

theorem Lin.neg (H : Lin f) : Lin (fun a => -f a) := by
  constructor
  · intro a b
    rw [H.add,neg_add]
  · intro s a
    rw [H.smul,smul_neg]

theorem Lin.sub (H : Lin f) (J : Lin h) : Lin (fun a => f a - h a) := by
  simp only [sub_eq_add_neg]; exact H.plus J.neg

theorem Lin.scale (H : Lin f) (t : k) : Lin (fun a => t • f a) := by
  constructor
  · intro a b
    rw [H.add,smul_add]
  · intro s a
    rw [H.smul,smul_comm]

theorem Lin.comp (H : Lin f) (J : Lin h) : Lin (fun a => f (h a)) := by
  constructor
  · intro a b
    rw [J.add,H.add]
  · intro s a
    rw [J.smul,H.smul]

theorem lin (T : L k A →ₗ[k] L k A) : Lin T := ⟨map_add _,map_smul _⟩

theorem parity_lin (k : Type u) [Field k] (g : A → ℤ) :
    Lin (parityX (k:=k) g) := (lin (θ g 1)).neg

theorem shear_lin (W : Prism.Odd D) (i j : Bool) : Lin (W.shear i j) :=
  (lin (D.mul (W.active i))).sub ((lin (D.mul.flip (W.active j))).comp (lin _))

theorem Lin.ext (H : Lin f) (J : Lin h)
    (e : ∀ i, f (letter₀ k i) = h (letter₀ k i)) : f = h := by
  funext a
  induction a using letter_ind with
  | zero =>
            have a : f 0 = 0 := by simpa only [zero_smul] using H.smul 0 0
            have b : h 0 = 0 := by simpa only [zero_smul] using J.smul 0 0
            exact a.trans b.symm
  | add a b ha hb => rw [H.add,J.add,ha,hb]
  | smul s a ha => rw [H.smul,J.smul,ha]
  | basis i => exact e i

#print axioms Lin.ext
#print axioms shear_lin
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
