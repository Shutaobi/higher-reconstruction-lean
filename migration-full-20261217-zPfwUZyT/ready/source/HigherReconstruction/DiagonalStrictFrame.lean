import HigherReconstruction.DiagonalStrictAssemble
import HigherReconstruction.HHBarCharBiModule

/-! # The strict dg map in homogeneous coordinates -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA StrictDG
universe u v
variable {k : Type u} {A B : Type v} [Field k] {g : A → ℤ} {h : B → ℤ}
    {D : RawDG k g} {E : RawDG k h} {p q : ℤ}
    {U V : DiagonalDGA.Algebra.{u,max u v} k}
    (F : Frame D U) (G : Frame E V) (α : Morphism (RingHom.id k) U V)

def chainOf : Chain U.c V.c where
  app n := {
    toFun := α.f.app n
    map_add' := map_add _
    map_smul' c x := map_smul (α.f.app n) c x }
  comm := α.f.comm

theorem chainOf_mul (x : U.c.X p) (y : U.c.X q) :
    (chainOf α).app (p+q) (U.m rfl x y) =
      V.m rfl ((chainOf α).app p x) ((chainOf α).app q y) := α.mul rfl x y

def readAt (n : ℤ) := Classical.choose ((F.encode n).exists_leftInverse_of_injective
  (LinearMap.ker_eq_bot.mpr (F.injective n)))

theorem read_encode (x : U.c.X p) : F.readAt p (F.encode p x) = x :=
  LinearMap.congr_fun (Classical.choose_spec ((F.encode p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (F.injective p)))) x

def onLetters : L k A →ₗ[k] L k B :=
  assemble g (fun p => (G.encode p).comp (((chainOf α).app p).comp (F.readAt p)))

theorem on_encode (x : U.c.X p) :
    F.onLetters G α (F.encode p x) = G.encode p ((chainOf α).app p x) := by
  rw [onLetters,assemble_apply _ (F.grade x),LinearMap.comp_apply,LinearMap.comp_apply,
    F.read_encode]

theorem get {x : L k A} (hx : Grade g p x) : ∃ a : U.c.X (p+1), F.encode (p+1) a = x :=
  F.onto (by rw [add_sub_cancel_right]; exact hx)

theorem induced_grade {x : L k A} (hx : Grade g p x) :
    Grade h p (F.onLetters G α x) := by
  obtain ⟨a,rfl⟩ := F.get hx
  rw [F.on_encode]
  simpa only [add_sub_cancel_right] using G.grade ((chainOf α).app (p+1) a)

theorem induced_chain (x : L k A) :
    E.d (F.onLetters G α x) = F.onLetters G α (D.d x) := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul c i ih => simp only [map_smul,ih]
  | basis i =>
    obtain ⟨a,ha⟩ := F.get (atom_grade g i)
    rw [← ha,F.on_encode,← G.d,← F.d,F.on_encode,(chainOf α).comm]

#print axioms on_encode
#print axioms induced_chain
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
