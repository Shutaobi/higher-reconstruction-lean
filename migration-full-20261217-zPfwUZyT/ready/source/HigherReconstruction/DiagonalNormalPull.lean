import HigherReconstruction.DiagonalNormalComparison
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
variable {C T U : Complex P} {N : Bimodule P Y}

/-- Product of the algebraic graded Hom spaces with no support condition
on the arities. Finite length and internal weight are not conflated. -/
abbrev Co (C : Complex P) (N : Bimodule P Y) (d : ℤ) :=
  ∀ n : ℕ, hom (C.M n) N d

theorem ext {f g : C.Co N d} (e : ∀ n x, (f n).val x = (g n).val x) : f=g :=
  funext fun n => Subtype.ext (LinearMap.ext (e n))

theorem atLength (f : C.Co N d) (n : ℕ) : EMap (C.M n) N d (f n).val := (f n).property

def diffAt (eq : d+1=e) (f : C.Co N d) : C.Co N e
  | 0 => 0
  | n+1 => ⟨parity k e • (f n).val.comp (C.D n),
    ((atLength f n).comp (C.linear n) (by omega : 1+d=e)).smul (parity k e)⟩

theorem diffAt_zero (eq : d+1=e) (f : C.Co N d) (x : C.X 0) :
    (diffAt eq f 0).val x = 0 := rfl
theorem diffAt_succ (eq : d+1=e) (f : C.Co N d) (x : C.X (n+1)) :
    (diffAt eq f (n+1)).val x = parity k e • (f n).val (C.D n x) := rfl

def differential (C : Complex P) (N : Bimodule P Y) (eq : d+1=e) : C.Co N d →ₗ[k] C.Co N e where
  toFun := diffAt eq
  map_add' f g := by
    apply ext
    intro n x
    cases n with
    | zero => exact (zero_add (0:Y)).symm
    | succ n =>
      exact smul_add (parity k e) ((f n).val _) ((g n).val _)
  map_smul' a f := by
    apply ext
    intro n x
    cases n with
    | zero => exact (show a • (0:Y) = 0 from smul_zero a).symm
    | succ n => exact smul_comm (parity k e) a ((f n).val (C.D n x))

theorem bottom (eq : d+1=e) (f : C.Co N d) (x : C.X 0) :
    (C.differential N eq f 0).val x = 0 := rfl

theorem upper (eq : d+1=e) (f : C.Co N d) (x : C.X (n+1)) :
    (C.differential N eq f (n+1)).val x = parity k e • (f n).val (C.D n x) := rfl

theorem square (eq : d+1=e) (et : e+1=t) (f : C.Co N d) :
    C.differential N et (C.differential N eq f) = 0 := by
  apply ext
  intro n x
  change _ = (0:Y)
  cases n with
  | zero => rfl
  | succ n =>
    rw [upper]
    cases n with
    | zero => rw [bottom,smul_zero]
    | succ n =>
      have e : C.D n (C.D (n+1) x) = 0 := C.cycle (n+1) x
      rw [upper,e,map_zero,smul_zero,smul_zero]

def Arrow.pull (a : Arrow C T) (N : Bimodule P Y) (d : ℤ) : T.Co N d →ₗ[k] C.Co N d where
  toFun f n := ⟨(f n).val.comp (a.f n), (atLength f n).comp (a.linear n) (zero_add _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Arrow.pull_at (a : Arrow C T) (f : T.Co N d) (n : ℕ) (x : C.X n) :
    (a.pull N d f n).val x = (f n).val (a.f n x) := rfl

theorem Arrow.pull_diff (a : Arrow C T) (eq : d+1=e) (f : T.Co N d) :
    C.differential N eq (a.pull N d f) = a.pull N e (T.differential N eq f) := by
  apply ext
  intro n x
  cases n with
  | zero => rfl
  | succ n => rw [upper,Arrow.pull_at,Arrow.pull_at,upper,a.step]

theorem Arrow.pull_comp (a : Arrow C T) (b : Arrow T U) (f : U.Co N d) :
    (a.thenDo b).pull N d f = a.pull N d (b.pull N d f) := rfl

#print axioms differential
#print axioms square
#print axioms Arrow.pull
#print axioms Arrow.pull_diff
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
variable {C T : Complex P} {N : Bimodule P Y} {a b : Arrow C T}

def Homotopy.dual (h : Homotopy a b) (N : Bimodule P Y) (eq : e+1=d) :
    T.Co N d →ₗ[k] C.Co N e where
  toFun f n := ⟨parity k d • (f (n+1)).val.comp (h.h n),
    ((atLength f (n+1)).comp (h.linear n) (by omega : -1+d=e)).smul _⟩
  map_add' f g := by
    apply ext;intro n x
    exact smul_add (parity k d) ((f (n+1)).val (h.h n x)) ((g (n+1)).val (h.h n x))
  map_smul' c f := by
    apply ext;intro n x
    exact smul_comm (parity k d) c ((f (n+1)).val (h.h n x))

theorem Homotopy.dual_at (h : Homotopy a b) (eq : e+1=d) (f : T.Co N d) (n : ℕ) (x : C.X n) :
    (h.dual N eq f n).val x = parity k d • (f (n+1)).val (h.h n x) := rfl

theorem Homotopy.dual_eq (h : Homotopy a b) (eq : e+1=d) (qt : d+1=t) (f : T.Co N d) :
    a.pull N d f - b.pull N d f =
      h.dual N qt (T.differential N qt f) + C.differential N eq (h.dual N eq f) := by
  apply ext
  intro n x
  change (a.pull N d f n).val x - (b.pull N d f n).val x =
    (h.dual N qt (T.differential N qt f) n).val x +
      (C.differential N eq (h.dual N eq f) n).val x
  rw [Arrow.pull_at,Arrow.pull_at,h.dual_at,upper,smul_smul,parity_sq,one_smul]
  cases n with
  | zero => rw [bottom,add_zero,h.base,map_sub]
  | succ n =>
    rw [upper,h.dual_at,smul_smul,parity_sq,one_smul,← map_add,h.step,map_sub]

theorem Homotopy.closed_eq (h : Homotopy a b) (eq : e+1=d) (qt : d+1=t)
    {f : T.Co N d} (hf : T.differential N qt f = 0) :
    a.pull N d f - b.pull N d f = C.differential N eq (h.dual N eq f) := by
  rw [h.dual_eq eq qt,hf,map_zero,zero_add]

#print axioms Homotopy.dual
#print axioms Homotopy.dual_eq
#print axioms Homotopy.closed_eq
end Complex
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
