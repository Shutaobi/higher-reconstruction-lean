import HigherReconstruction.DiagonalNormalVectorLift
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

/-- Resolutions in nonnegative *length*, with internal suspended differential
of degree one. The augmentation to the original algebra is degree zero. -/
structure Complex (P : Pieces k A) where
  X : ℕ → Type
  [group : ∀ n, AddCommGroup (X n)]
  [vector : ∀ n, Module k (X n)]
  M : ∀ n, Bimodule P (X n)
  D : ∀ n, X (n+1) →ₗ[k] X n
  ε : X 0 →ₗ[k] A
  linear : ∀ n, EMap (M (n+1)) (M n) 1 (D n)
  augment : EMap (M 0) (regular P) 0 ε
  onto : Function.Surjective ε
  exact0 : ∀ x, ε x = 0 ↔ ∃ y, D 0 y = x
  exactS : ∀ n x, D n x = 0 ↔ ∃ y, D (n+1) y = x
  proj : ∀ n, Projective (M n)

attribute [instance] Complex.group Complex.vector

namespace Complex
variable {C T U : Complex P}

def closed (C : Complex P) : ∀ n, C.X n → Prop
  | 0, x => C.ε x = 0
  | n+1, x => C.D n x = 0

theorem exactZ (C : Complex P) (n : ℕ) (x : C.X n) :
    C.closed n x ↔ ∃ y, C.D n y = x := by
  cases n with
  | zero => exact C.exact0 x
  | succ n => exact C.exactS n x

theorem cycle (C : Complex P) (n : ℕ) (x : C.X (n+1)) : C.closed n (C.D n x) :=
  (C.exactZ n _).mpr ⟨x,rfl⟩

structure Arrow (C T : Complex P) where
  f : ∀ n, C.X n →ₗ[k] T.X n
  linear : ∀ n, EMap (C.M n) (T.M n) 0 (f n)
  base : ∀ x, T.ε (f 0 x) = C.ε x
  step : ∀ n x, T.D n (f (n+1) x) = f n (C.D n x)

def refl (C : Complex P) : Arrow C C where
  f _ := LinearMap.id
  linear _ := EMap.id _
  base _ := rfl
  step _ _ := rfl

def Arrow.thenDo (F : Arrow C T) (G : Arrow T U) : Arrow C U where
  f n := (G.f n).comp (F.f n)
  linear n := (G.linear n).comp (F.linear n) rfl
  base x := by rw [LinearMap.comp_apply,G.base,F.base]
  step n x := by rw [LinearMap.comp_apply,G.step,F.step,LinearMap.comp_apply]

structure Stage (C T : Complex P) (n : ℕ) where
  f : C.X n →ₗ[k] T.X n
  linear : EMap (C.M n) (T.M n) 0 f
  cycle : ∀ x, C.closed n x → T.closed n (f x)

theorem first (C T : Complex P) : ∃ s : Stage C T 0, ∀ x, T.ε (s.f x) = C.ε x := by
  obtain ⟨g,hg,e⟩ := C.proj 0 C.augment T.augment (fun x => T.onto _) (d:=0) rfl
  exact ⟨⟨g,hg,fun x hx => (e x).trans hx⟩,e⟩

theorem next (s : Stage C T n) :
    ∃ t : Stage C T (n+1), ∀ x, T.D n (t.f x) = s.f (C.D n x) := by
  have h : EMap (C.M (n+1)) (T.M n) 1 (s.f.comp (C.D n)) :=
    s.linear.comp (C.linear n) rfl
  obtain ⟨g,hg,e⟩ := C.proj (n+1) h (T.linear n)
    (fun x => (T.exactZ _ _).mp (s.cycle _ (C.cycle n x))) (d:=0) rfl
  refine ⟨⟨g,hg,?_⟩,e⟩
  intro x hx
  change C.D n x = 0 at hx
  change T.D n (g x) = 0
  rw [e,LinearMap.comp_apply,hx,map_zero]

def rise (C T : Complex P) : ∀ n, Stage C T n
  | 0 => (first C T).choose
  | n+1 => (next (rise C T n)).choose

def compare (C T : Complex P) : Arrow C T where
  f n := (rise C T n).f
  linear n := (rise C T n).linear
  base := (first C T).choose_spec
  step n := (next (rise C T n)).choose_spec

#print axioms Arrow.thenDo
#print axioms first
#print axioms next
#print axioms compare
end Complex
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

namespace Complex
variable {C T : Complex P} (F G : Arrow C T)

structure Homotopy where
  h : ∀ n, C.X n →ₗ[k] T.X (n+1)
  linear : ∀ n, EMap (C.M n) (T.M (n+1)) (-1) (h n)
  base : ∀ x, T.D 0 (h 0 x) = F.f 0 x - G.f 0 x
  step : ∀ n x, T.D (n+1) (h (n+1) x) + h n (C.D n x) = F.f (n+1) x - G.f (n+1) x

structure HStage (n : ℕ) where
  h : C.X n →ₗ[k] T.X (n+1)
  linear : EMap (C.M n) (T.M (n+1)) (-1) h
  onZ : ∀ x, C.closed n x → T.D n (h x) = F.f n x - G.f n x

theorem initial : ∃ s : HStage F G 0, ∀ x, T.D 0 (s.h x) = F.f 0 x - G.f 0 x := by
  have a := (F.linear 0).sub (G.linear 0)
  have b : ∀ x, ∃ y, T.D 0 y = (F.f 0 - G.f 0) x := by
    intro x
    apply (T.exact0 _).mp
    rw [LinearMap.sub_apply,map_sub,F.base,G.base,sub_self]
  obtain ⟨h,hg,e⟩ := C.proj 0 a (T.linear 0) b (d:=-1) rfl
  exact ⟨⟨h,hg,fun x _ => e x⟩,e⟩

theorem advance (s : HStage F G n) :
    ∃ t : HStage F G (n+1),
      ∀ x, T.D (n+1) (t.h x) + s.h (C.D n x) = F.f (n+1) x - G.f (n+1) x := by
  have a := ((F.linear (n+1)).sub (G.linear (n+1))).sub (s.linear.comp (C.linear n) rfl)
  have b : ∀ x, ∃ y, T.D (n+1) y = (F.f (n+1) - G.f (n+1) - s.h.comp (C.D n)) x := by
    intro x
    apply (T.exactS n _).mp
    rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,map_sub,
      F.step,G.step,s.onZ _ (C.cycle n x),sub_self]
  obtain ⟨h,hg,e⟩ := C.proj (n+1) a (T.linear (n+1)) b (d:=-1) rfl
  refine ⟨⟨h,hg,?_⟩,?_⟩
  · intro x hx
    change C.D n x = 0 at hx
    rw [e,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,hx,map_zero,sub_zero]
  · intro x
    rw [e,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,sub_add_cancel]

def staircase : ∀ n, HStage F G n
  | 0 => (initial F G).choose
  | n+1 => (advance F G (staircase n)).choose

def homotopy : Homotopy F G where
  h n := (staircase F G n).h
  linear n := (staircase F G n).linear
  base := (initial F G).choose_spec
  step n := (advance F G (staircase F G n)).choose_spec

structure Inverse (A : Arrow C T) where
  back : Arrow T C
  left : Homotopy (A.thenDo back) (refl C)
  right : Homotopy (back.thenDo A) (refl T)

def Arrow.inverse (A : Arrow C T) : Inverse A where
  back := compare T C
  left := homotopy _ _
  right := homotopy _ _

#print axioms initial
#print axioms advance
#print axioms homotopy
#print axioms Arrow.inverse
end Complex
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
