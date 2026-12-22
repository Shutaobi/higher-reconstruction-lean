import HigherReconstruction.DiagonalNormalCutApi
import HigherReconstruction.HHAngularAxisSection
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

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

/- The genuine averaged first Taylor representative supplied by the
CF calculus, before passing to cohomology, on every supported slice. -/
variable (B : Palette k I)

def chooseFirst (d : ℤ) : Cells k I d →ₗ[k] Forms k I d :=
  ((readLarge (regular (evenBar k I)) d).symm.toLinearMap).comp (CF.totalOperator B d)

theorem read_choice (a : Cells k I d) :
    readLarge (regular (evenBar k I)) d (chooseFirst B d a) = CF.totalOperator B d a :=
  LinearEquiv.apply_symm_apply _ _

theorem choice_closed (a : Cells k I d) : (ordinaryHH k I).d d (chooseFirst B d a) = 0 :=
  (closed_words (CF.totalOperator B d a)).mpr (CF.totalClosed B d a)

theorem choice_both {a : Cells k I d} (h : a ∈ sourcePart k I α s d) :
    chooseFirst B d a ∈ targetPart k I α s d := by
  rw [targetPart_iff,read_choice]
  refine ⟨CF.totalExterior B d a α h.1,?_⟩
  intro n hn
  change CF.signedSection B d (a n) = 0
  rw [h.2 n hn,map_zero]

theorem choice_section (a : Cells k I d) :
    restrict k I d (chooseFirst B d a) = a := by
  funext n
  apply Subtype.ext
  funext m
  change (readSmall _ d ((comparison k I).pull (regular (evenBar k I)) d
    (chooseFirst B d a)) n).val m = _
  rw [comparison_at,read_choice]
  exact CF.signedSection_at B d (a n) m

def first (α : ℤ) (s : Set ℤ) : Chain (source k I α s) (target k I α s) where
  app d := (chooseFirst B d).restrict (p:=sourcePart k I α s d)
    (q:=targetPart k I α s d) (fun _ hf => choice_both B hf)
  comm d x := by
    apply Subtype.ext
    change (ordinaryHH k I).d d (chooseFirst B d x.val) = chooseFirst B (d+1) 0
    rw [choice_closed,map_zero]

theorem first_at (a : ↥(sourcePart k I α s d)) :
    readLarge (regular (evenBar k I)) d ((first B α s).app d a).val =
      CF.totalOperator B d a.val := read_choice B _

theorem first_section (α : ℤ) (s : Set ℤ) (d : ℤ) (a : (source k I α s).X d) :
    (restriction k I α s).app d ((first B α s).app d a) = a :=
  Subtype.ext (choice_section B a.val)

/- A cochain section of a quasi-isomorphism from a complex to a
zero-differential complex is a quasi-isomorphism in the other direction. -/
omit [CharZero k] in
theorem section_quasi {C D : Cochain.{0,0} k} (f : Chain C D) (g : Chain D C)
    (zero : ∀ d x, C.d d x=0) (q : Quasi g)
    (section_eq : ∀ d x, g.app d (f.app d x) = x) : Quasi f where
  lift := by
    intro d y hy
    let x := g.app (d+1) y
    have h : D.d (d+1) (y-f.app (d+1) x)=0 := by
      rw [map_sub,hy,f.comm,zero,map_zero,sub_zero]
    obtain ⟨z,hz⟩ := q.detect d (y-f.app (d+1) x) h
      ⟨0,by rw [map_zero,map_sub,section_eq,show g.app (d+1) y = x from rfl,sub_self]⟩
    exact ⟨x,zero _ _,z,by rw [hz];abel⟩
  detect := by
    rintro d x _ ⟨z,hz⟩
    exact ⟨g.app d z,by rw [g.comm,hz,section_eq]⟩

theorem first_quasi (α : ℤ) (s : Set ℤ) : Quasi (first B α s) :=
  section_quasi _ _ (fun _ _ => rfl) (restriction_quasi k I α s) (first_section B α s)

def tailFirst (M r : ℤ) : Chain (tailSource k I M r) (tailTarget k I M r) :=
  assembled (fun α => first B α (allowed M r α))

theorem tail_quasi (M r : ℤ) : Quasi (tailFirst B M r) :=
  assembled_quasi (f:=fun α => first B α (allowed M r α))
    fun α => first_quasi B α (allowed M r α)

#print axioms choice_both
#print axioms choice_section
#print axioms first_quasi
#print axioms tail_quasi
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
