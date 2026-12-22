import HigherReconstruction.DiagonalNormalClip
import HigherReconstruction.DiagonalNormalRead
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

open Components
variable {Q : Pieces k A}

abbrev Full (P : Pieces k A) (d : ℤ) := (normalized P).Co (regular P) d

/-- Exterior change α in unsuspended coordinates is change α+n
on the suspended input complex at length n. -/
def HasChange (Q : Pieces k A) (α : ℤ) (f : Full P d) : Prop :=
  ∀ (n : ℕ) ⦃r x⦄, x ∈ Q.grade n r → (f n).val x ∈ Q.G (α+n+r)

theorem parallel_large (a : Joint P.G Q.G) (n : ℕ) :
    Parallel (large P n) (large Q n) := ⟨joint_outer a n,rfl,rfl⟩

theorem parallel_regular (a : Joint P.G Q.G) :
    Parallel (regular P) (regular Q) := ⟨a,rfl,rfl⟩

def sliceAt (a : Joint P.G Q.G) (α : ℤ) (f : Full P d) : Full P d :=
  fun n => ⟨clip (large Q n) (regular Q) (α+n) (f n).val,
    EMap.clipped (Complex.atLength f n) a (parallel_large a n) (parallel_regular a) _⟩

theorem slice_homogeneous (a : Joint P.G Q.G) (α : ℤ) (f : Full P d)
    {x : Outer k A n} (hx : x ∈ Q.grade n r) :
    (sliceAt a α f n).val x = extract Q.direct (α+n+r) ((f n).val x) :=
  clip_at (large Q n) (regular Q) (α+n) (f n).val hx

theorem slice_pure (a : Joint P.G Q.G) (α : ℤ) (f : Full P d) :
    HasChange Q α (sliceAt a α f) := by
  intro n r x hx
  rw [slice_homogeneous a α f hx]
  exact extract_mem _ _ _

theorem slice_fixed (a : Joint P.G Q.G) {α : ℤ} {f : Full P d} (h : HasChange Q α f) :
    sliceAt a α f = f := by
  funext n
  apply Subtype.ext
  exact clip_fixed (U:=large Q n) (V:=regular Q) (l:=α+n) (f:=(f n).val) (h n)

theorem slice_at_zero (a : Joint P.G Q.G) (α : ℤ) {f : Full P d} (h : f n=0) :
    sliceAt a α f n = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  refine (large Q n).all (fun z => (sliceAt a α f n).val z = (0:A)) x ?_ ?_ ?_
  · intro r z hz;rw [slice_homogeneous a α f (r:=r) hz,h];exact map_zero _
  · exact map_zero _
  · intro u v hu hv;rw [map_add,hu,hv,add_zero]

def slice (a : Joint P.G Q.G) (α d : ℤ) : Module.End k (Full P d) where
  toFun := sliceAt a α
  map_add' f g := by
    apply Complex.ext
    intro n x
    refine (large Q n).all (fun z => (sliceAt a α (f+g) n).val z =
      (sliceAt a α f n).val z + (sliceAt a α g n).val z) x ?_ ?_ ?_
    · intro r z hz
      rw [slice_homogeneous a α _ (r:=r) hz,slice_homogeneous a α f (r:=r) hz,
        slice_homogeneous a α g (r:=r) hz]
      exact map_add _ _ _
    · simp
    · intro u v hu hv;rw [map_add,hu,hv,map_add,map_add,add_add_add_comm]
  map_smul' b f := by
    apply Complex.ext
    intro n x
    refine (large Q n).all (fun z => (sliceAt a α (b • f) n).val z =
      b • (sliceAt a α f n).val z) x ?_ ?_ ?_
    · intro r z hz
      rw [slice_homogeneous a α _ (r:=r) hz,slice_homogeneous a α f (r:=r) hz]
      exact map_smul _ _ _
    · simp
    · intro u v hu hv;rw [map_add,hu,hv,map_add,smul_add]

theorem slice_diff (a : Joint P.G Q.G) (s : P.sign = Q.sign) (α : ℤ) (eq : d+1=e)
    (f : Full P d) :
    sliceAt a α ((normalized P).differential (regular P) eq f) =
      (normalized P).differential (regular P) eq (sliceAt a α f) := by
  funext n
  cases n with
  | zero => exact slice_at_zero a α (f:=(normalized P).differential (regular P) eq f) rfl
  | succ n =>
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    let u := (normalized P).differential (regular P) eq f
    let v := (normalized P).differential (regular P) eq (sliceAt a α f)
    refine (large Q (n+1)).all (fun z => (sliceAt a α u (n+1)).val z =
      (v (n+1)).val z) x ?_ ?_ ?_
    · intro r z hz
      have hd : (normalized P).D n z ∈ Q.grade n (r+1) := by
        change delta P.sign n z ∈ _
        rw [s];exact Q.delta_grade hz rfl
      rw [slice_homogeneous a α u (r:=r) hz]
      dsimp only [u,v]
      rw [Complex.upper eq f,Complex.upper eq (sliceAt a α f),
        slice_homogeneous a α f hd,map_smul,show α+((n+1:ℕ):ℤ)+r=α+n+(r+1) by omega]
    · simp
    · intro b c hb hc;rw [map_add,hb,hc,map_add]

#print axioms slice
#print axioms slice_fixed
#print axioms slice_pure
#print axioms slice_diff
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
