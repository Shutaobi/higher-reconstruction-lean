import HigherReconstruction.OGChain

/-!
# Concentration in one h-weight in each degree of the initial algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
open Ordinary

variable {A : Discrete k V} {B : Discrete k W} {i j : ℤ}

def Single (A : Discrete k V) (n : ℤ) : Prop := ∀ x, x ∈ A.pc.C n

namespace Single
variable (h : Single A i)
include h

theorem outside (hne : j ≠ i) {x : V} (hx : x∈A.C j) : x = 0 := by
  apply separated (k:=k)
  intro l
  rw [map_zero]
  exact h l j hne _ hx

theorem other (hne : j ≠ i) {l : Dual k V} (hl : l∈A.pc.C j) : l = 0 :=
  (extract_same (h l)).symm.trans (extract_other hne hl)

theorem d_zero (l : Dual k V) : A.pc.d l=0 :=
  h.other (j:=i+1) (by omega) (A.pc.shift (h l))

theorem retract (p : Idem A) : Single p.range i :=
  fun x => (p.dual_retract x) ▸ p.into.pc.graded (h (p.onto.pc.f x))

theorem shift : Single A.appendH (i-1) := by
  intro l n hn v hv
  exact h l (n+1) (by omega) v hv

theorem tensor (h' : Single B j) : Single (A.tensor B) (i+j) := by
  intro l n hn v hv
  refine A.tensor_induction B n (fun z _ => l z = 0) ?_ (map_zero _) ?_ ?_ v hv
  · intro a b x y hab hx hy _
    by_cases ha : a=i
    · rw [h'.outside (j:=b) (by omega) hy,TensorProduct.tmul_zero,map_zero]
    · rw [h.outside ha hx,TensorProduct.zero_tmul,map_zero]
  · intro x y _ _ hx hy;rw [map_add,hx,hy,add_zero]
  · intro r x _ hx;rw [map_smul,hx,smul_zero]

theorem first (D : Pointed A) (hi : i=0) (q : ℕ) :
    Single (D.corners.pieces.first q).data (-(q:ℤ)) := by
  subst i
  induction q with
  | zero => exact h.retract D.de
  | succ q ih =>
    rw [show -((q+1:ℕ):ℤ) = (-(q:ℤ)-1)+0 from by omega]
    exact ih.shift.tensor (h.retract D.ede)

theorem word (D : Pointed A) (hi : i=0) (q : ℕ) :
    Single (D.corners.pieces.word q).data (-(q:ℤ)) := by
  subst i
  cases q with
  | zero => exact h
  | succ q =>
    rw [show -((q+1:ℕ):ℤ) = (-(q:ℤ)-1)+0 from by omega]
    exact (h.first D rfl q).shift.tensor (h.retract D.ed)

#print axioms d_zero
#print axioms word
end Single
end Joint
end HigherReconstruction.PCDual
