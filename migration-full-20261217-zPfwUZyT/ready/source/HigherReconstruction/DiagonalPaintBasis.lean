import HigherReconstruction.DiagonalPaintFrame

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

namespace Palette
variable (R : Palette B W t)

def colored (k : Type u) [Field k] : List Bool → List A → Prism.Path k A
  | i::s,b::w => (letter₀ k b,i)::colored k s w
  | _,_ => []

theorem decompose (u : Walk B x y) (h : Pure (R.path u)) :
    ∃ w : List A, R.path u = colored k (labels (R.path u)) w ∧
      tensor (R.path u) = word w ∧ u.deg = degree g w := by
  induction u with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | @cons j l p a u ih =>
    obtain ⟨b,hb⟩ := h _ List.mem_cons_self
    change R.enc j l p a = letter₀ k b at hb
    have g₀ := R.grade a b (by rw [hb]; simp [letter₀])
    obtain ⟨w,e,f,q⟩ := ih h.tail
    refine ⟨b::w,?_,?_,?_⟩
    · change (R.enc j l p a,j)::R.path u = (letter₀ k b,j)::colored k (labels (R.path u)) w
      rw [hb]; exact congrArg (List.cons _) e
    · rw [path_cons,tensor_cons,hb,f,letter₀,letter_single,one_smul,← word_append];rfl
    · rw [Walk.deg_cons,q,← g₀];simp [BarTriangular.degree]

variable (c : Walk.Cycle B 0)

def value (u : Walk B x y) := R.enc x y u.deg (c.terms u (add_zero _))

def Named (y : Bool) (js : List Bool) (w : List A) : Prop :=
  ∃ x, ∃ u : Walk B x y, R.path u = colored k js w ∧ u.deg = degree g w

open Classical in
def sample (y : Bool) (js : List Bool) (w : List A) : L k A :=
  if h : R.Named y js w then R.value c h.choose_spec.choose else 0

theorem sample_grade (y : Bool) (js : List Bool) (w : List A) :
    Grade g (degree g w + (-1)) (R.sample c y js w) := by
  unfold sample
  split
  · rename_i h
    have eq := h.choose_spec.choose_spec.2
    intro a ha
    exact (R.grade _ a ha).trans (congrArg (·+(-1)) eq)
  · simp [Grade]

theorem sample_eq (u : Walk B x y) (hu : Pure (R.path u)) (w : List A)
    (e : R.path u = colored k (labels (R.path u)) w) (d : u.deg = degree g w) :
    R.sample c y (labels (R.path u)) w = R.value c u := by
  have h : R.Named y (labels (R.path u)) w := ⟨x,u,e,d⟩
  rw [sample,dif_pos h]
  have b := e.trans h.choose_spec.choose_spec.1.symm
  generalize h.choose_spec.choose = v at b ⊢
  have a := (R.path_stop u).symm.trans ((congrArg (stop y) b).trans (R.path_stop v))
  generalize h.choose = x' at v b a ⊢
  subst x'
  exact congrArg (R.value c) (R.path_inj u v hu b).symm

#print axioms decompose
#print axioms sample_grade
#print axioms sample_eq
end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
