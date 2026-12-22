import HigherReconstruction.ContactExteriorAxis

/-! Build the joint divided-power resolution by repeatedly adjoining the
actual signed pair of finite coefficient columns. The augmentation is
split / contractible relative to any starting differential, uniformly
in the number of exterior variables. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.ExteriorAxis
universe u
variable {k X Y Z : Type u} [Field k]
variable [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
variable [AddCommGroup Z] [Module k Z]

structure Split (dx : X →ₗ[k] X) (dy : Y →ₗ[k] Y) where
  p : X →ₗ[k] Y
  i : Y →ₗ[k] X
  h : X →ₗ[k] X
  pi : ∀ y, p (i y) = y
  pd : ∀ x, p (dx x) = dy (p x)
  id : ∀ y, dx (i y) = i (dy y)
  retract : ∀ x, dx (h x) + h (dx x) + i (p x) = x

def Split.identity (d : X →ₗ[k] X) : Split d d where
  p := LinearMap.id
  i := LinearMap.id
  h := 0
  pi x := rfl
  pd x := rfl
  id x := rfl
  retract x := by simp

def Split.trans {dx : X →ₗ[k] X} {dy : Y →ₗ[k] Y} {dz : Z →ₗ[k] Z}
    (a : Split dx dy) (b : Split dy dz) : Split dx dz where
  p := b.p ∘ₗ a.p
  i := a.i ∘ₗ b.i
  h := a.h + (a.i ∘ₗ b.h ∘ₗ a.p)
  pi z := by simp [a.pi,b.pi]
  pd x := by simp [a.pd,b.pd]
  id z := by simp [a.id,b.id]
  retract x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply,map_add,a.id,a.pd]
    calc
      _ = dx (a.h x) + a.h (dx x) +
          a.i (dy (b.h (a.p x)) + b.h (dy (a.p x)) + b.i (b.p (a.p x))) := by
            simp only [map_add]
            abel
      _ = x := by rw [b.retract, a.retract]

def splitAxis (d : X →ₗ[k] X) : Split (differential d) d where
  p := project
  i := include0
  h := homotopy
  pi := p_i
  pd := p_chain d
  id := i_chain d
  retract := deformation_retract d

structure Complex (k : Type u) [Field k] where
  V : Type u
  [group : AddCommGroup V]
  [module : Module k V]
  d : V →ₗ[k] V
  square : ∀ x, d (d x) = 0

attribute [instance] Complex.group Complex.module

def Complex.axis (D : Complex k) : Complex k where
  V := Axis D.V
  d := differential D.d
  square := d_square D.d D.square

def Complex.tensorAxes (D : Complex k) : ℕ → Complex k
  | 0 => D
  | n+1 => (D.tensorAxes n).axis

def Complex.collapse (D : Complex k) : ∀ n, Split (D.tensorAxes n).d D.d
  | 0 => Split.identity D.d
  | n+1 => (splitAxis (D.tensorAxes n).d).trans (D.collapse n)

theorem Complex.exact_of_collapse (D : Complex k) (n : ℕ)
    (x : (D.tensorAxes n).V) (closed : (D.tensorAxes n).d x = 0)
    (aug_zero : (D.collapse n).p x = 0) :
    ∃ y : (D.tensorAxes n).V, (D.tensorAxes n).d y = x := by
  exact ⟨(D.collapse n).h x, by
    simpa [closed,aug_zero] using (D.collapse n).retract x⟩

theorem Complex.collapse_surjective (D : Complex k) (n : ℕ) :
    Function.Surjective (D.collapse n).p :=
  fun y => ⟨(D.collapse n).i y,(D.collapse n).pi y⟩

#print axioms Complex.exact_of_collapse
#print axioms Complex.collapse_surjective
end HigherReconstruction.ContactFormal.ExteriorAxis
