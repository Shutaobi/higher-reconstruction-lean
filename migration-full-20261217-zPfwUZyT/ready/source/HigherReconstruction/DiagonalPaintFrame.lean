import HigherReconstruction.DiagonalPaintSlots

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


/-- A homogeneous basis shared by all four colored arrow complexes.
The shear term acts on the target first and the source second. -/
structure Palette (B : Table.{u,max u v,0} k Bool) (W : Prism.Odd D) (t : k) where
  enc : ∀ i j p, (B.hom i j).X p →ₗ[k] L k A
  grade : ∀ {i j p} (a : (B.hom i j).X p), Grade g (p-1) (enc i j p a)
  inj : ∀ i j p, Function.Injective (enc i j p)
  onto : ∀ i j p a, Grade g (p-1) a → ∃ u, enc i j p u = a
  mul : ∀ {i j l p q n} (e : p+q=n) (a : (B.hom j l).X p) (b : (B.hom i j).X q),
    enc i l n (B.m e a b) = D.mul (enc j l p a) (enc i j q b)
  deriv : ∀ {i j p} (a : (B.hom i j).X p),
    enc i j (p+1) ((B.hom i j).d p a) =
      D.d (enc i j p a) + t • W.shear j i (enc i j p a)

namespace Palette
variable (R : Palette B W t)

def path (u : Walk B x y) : Prism.Path k A :=
  Walk.rec (motive:=fun _ _ => Prism.Path k A) []
    (fun {y z p} a _ ih => (R.enc y z p a,y)::ih) u

@[simp] theorem path_nil (x : Bool) : R.path (.nil x) = [] := rfl

@[simp] theorem path_cons (a : (B.hom y z).X p) (u : Walk B x y) :
    R.path (.cons a u) = (R.enc y z p a,y)::R.path u := rfl

theorem path_stop (u : Walk B x y) : stop y (R.path u) = x := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih

theorem path_append (v : Walk B y z) (u : Walk B x y) :
    R.path (v.append u) = R.path v ++ R.path u := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [Walk.append_cons,path_cons,ih,path_cons,List.cons_append]

theorem exists_word (y : Bool) (w : Prism.Path k A) (h : Pure w) :
    ∃ x, ∃ u : Walk B x y, R.path u = w := by
  induction w generalizing y with
  | nil => exact ⟨y,.nil y,rfl⟩
  | cons a w ih =>
    rcases a with ⟨a,j⟩
    obtain ⟨l,hl⟩ := h (a,j) List.mem_cons_self
    change a = letter₀ k l at hl
    obtain ⟨v,hv⟩ := R.onto j y (g l+1) (letter₀ k l)
      (by rw [add_sub_cancel_right];exact atom_grade _ _)
    obtain ⟨x,u,hu⟩ := ih j h.tail
    exact ⟨x,.cons v u,by rw [path_cons,hv,hu,hl]⟩

theorem path_inj (u v : Walk B x y) (h : Pure (R.path u)) (e : R.path u = R.path v) :
    u = v := by
  induction u with
  | nil => cases v <;> first | rfl | simp at e
  | @cons j l p a u ih =>
    cases v with
    | nil => simp at e
    | @cons i _ q b v =>
      rw [path_cons,path_cons,List.cons.injEq,Prod.mk.injEq] at e
      obtain ⟨⟨eq,rfl⟩,e⟩ := e
      obtain ⟨s,hs⟩ := h _ List.mem_cons_self
      change R.enc _ _ p a = letter₀ k s at hs
      have H := R.grade a s (by rw [hs];simp [letter₀])
      have J := R.grade b s (by rw [← eq,hs];simp [letter₀])
      have d : p=q := by omega
      subst q
      rw [R.inj _ _ _ eq,ih v h.tail e]

#print axioms exists_word
#print axioms path_inj
end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
