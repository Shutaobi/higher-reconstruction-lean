import HigherReconstruction.DiagonalDGADerived
import HigherReconstruction.DiagonalActionEvaluation

/-! # The right regular module and strict evaluation at its identity -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}

namespace Algebra

def reg (L : Algebra.{v,w} R) : ModuleR L.source where
  c _ := L.c
  act _ _ _ e := (L.m e).flip
  unital _ _ x := (L.unit x).2
  assoc _ _ _ x g f := L.assoc rfl rfl x g f
  leibniz _ _ x g := L.leibniz rfl x g

variable (M : ModuleR L.source)
def element (n : ℤ) : (M.c ()).X n →ₗ[R] (maps L.reg M).X n where
  toFun x := ⟨fun _ q t e => (M.act (X:=()) (Y:=()) n q t e.down).flip x,by
    intro X Y q r s t m a b c e g y
    subst s
    exact (act_assoc (X:=()) (Y:=()) (Z:=()) M b e c x y g).symm⟩
  map_add' x y := by
    apply graded_ext
    intro X q t e g
    exact map_add (M.act (X:=()) (Y:=()) n q t e g) x y
  map_smul' c x := by
    apply graded_ext
    intro X q t e g
    exact map_smul (M.act (X:=()) (Y:=()) n q t e g) c x

theorem element_eq (e : n+q=t) (x : (M.c ()).X n) (g : L.c.X q) :
    (element M n x).val () q t ⟨e⟩ g = M.act (X:=()) (Y:=()) n q t e g x :=
  rfl

def ev : Chain (maps L.reg M) (M.c ()) :=
  test M (M:=L.reg) (X:=()) ⟨L.u,L.du⟩

theorem ev_apply (z : (maps L.reg M).X n) :
    (ev M).app n z = z.val () 0 n ⟨add_zero n⟩ L.u := rfl

theorem element_ev (z : (maps L.reg M).X n) :
    element M n ((ev M).app n z) = z := by
  apply graded_ext
  intro X q t e g
  have h := z.property (X:=()) (Y:=()) (zero_add q) (add_zero n) e e g L.u
  change z.val () q t ⟨e⟩ (L.m (zero_add q) L.u g) = _ at h
  rw [(L.unit g).1] at h
  exact h.symm

theorem ev_bij (n : ℤ) : Function.Bijective ((ev M).app n) :=
  ⟨Function.LeftInverse.injective (g:=element M n) (element_ev M),
    fun x => ⟨element M n x,M.unital () n x⟩⟩

theorem element_d (x : (M.c ()).X n) :
    (maps L.reg M).d n (element M n x) = element M (n+1) ((M.c ()).d n x) := by
  apply (ev_bij M (n+1)).1
  have h (m : ℤ) (y : (M.c ()).X m) : (ev M).app m (element M m y) = y := M.unital () m y
  rw [← (ev M).comm,h,h]

#print axioms ev_bij
#print axioms element_d
end Algebra
end
end HigherReconstruction.DiagonalDGA
