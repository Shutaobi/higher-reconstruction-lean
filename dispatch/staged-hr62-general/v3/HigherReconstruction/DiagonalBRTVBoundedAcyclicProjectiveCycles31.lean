import HigherReconstruction.DiagonalBRTVBoundedCoh
import HigherReconstruction.DiagonalAcyclic
import Mathlib.Algebra.Module.Projective

/-! In the actual bounded projective acyclic cochain complex, every
cycle module is projective. Backward split-kernel induction starts
above the original upper bound, with no chosen replacement complex. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]
variable (A : BoundedCoh R)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev foldCycles31 (i : ℤ) := LinearMap.ker (A.cochain.d i)

def foldToNextCycle31 (i : ℤ) : A.cochain.X i →ₗ[R] foldCycles31 A (i+1) :=
  (A.cochain.d i).codRestrict _ (fun x => LinearMap.mem_ker.mpr (A.cochain.dd i x))

theorem foldToNextCycle_surj31 (ha : DiagonalEnriched.Acyclic A.cochain) (i : ℤ) :
    Function.Surjective (foldToNextCycle31 A i) := by
  intro x
  obtain ⟨y,hy⟩ := ha i x.val (LinearMap.mem_ker.mp x.property)
  exact ⟨y,Subtype.ext hy⟩

def foldCycleDrop31 (i : ℤ) (t : foldCycles31 A (i+1) →ₗ[R] A.cochain.X i)
    (ht : (foldToNextCycle31 A i).comp t = LinearMap.id) : A.cochain.X i →ₗ[R] foldCycles31 A i :=
  (LinearMap.id - t.comp (foldToNextCycle31 A i)).codRestrict _ (by
    intro x
    apply LinearMap.mem_ker.mpr
    change A.cochain.d i (x-t (foldToNextCycle31 A i x))=0
    have hz : A.cochain.d i (t (foldToNextCycle31 A i x)) = A.cochain.d i x :=
      congrArg Subtype.val (LinearMap.congr_fun ht (foldToNextCycle31 A i x))
    rw [map_sub,hz,sub_self])

theorem foldCycleDrop_retract31 (i : ℤ) (t : foldCycles31 A (i+1) →ₗ[R] A.cochain.X i)
    (ht : (foldToNextCycle31 A i).comp t = LinearMap.id) :
    (foldCycleDrop31 A i t ht).comp (foldCycles31 A i).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val-t (foldToNextCycle31 A i x.val) = x.val
  have h : foldToNextCycle31 A i x.val = 0 := Subtype.ext (LinearMap.mem_ker.mp x.property)
  rw [h,map_zero,sub_zero]

theorem foldCycles_projective_step31 (ha : DiagonalEnriched.Acyclic A.cochain) (i : ℤ)
    (hAi : Module.Projective R (A.cochain.X i))
    (hnext : Module.Projective R (foldCycles31 A (i+1))) :
    Module.Projective R (foldCycles31 A i) := by
  letI := hAi
  letI := hnext
  obtain ⟨t,ht⟩ := Module.projective_lifting_property (foldToNextCycle31 A i)
    (LinearMap.id : foldCycles31 A (i+1) →ₗ[R] foldCycles31 A (i+1))
    (foldToNextCycle_surj31 A ha i)
  exact Module.Projective.of_split (foldCycles31 A i).subtype (foldCycleDrop31 A i t ht)
    (foldCycleDrop_retract31 A i t ht)

theorem foldCycles_projective_above31 (i : ℤ) (hi : A.upper < i) :
    Module.Projective R (foldCycles31 A i) := by
  letI : Subsingleton (A.cochain.X i) := A.outside i (Or.inr hi)
  exact Module.Projective.of_split (0 : foldCycles31 A i →ₗ[R] R) (0 : R →ₗ[R] foldCycles31 A i)
    (LinearMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _))

theorem foldCycles_projective31 (ha : DiagonalEnriched.Acyclic A.cochain)
    (hA : ∀ i, Module.Projective R (A.cochain.X i)) (i : ℤ) :
    Module.Projective R (foldCycles31 A i) := by
  have aux : ∀ n : ℕ, Module.Projective R (foldCycles31 A (A.upper+1-(n:ℤ))) := by
    intro n
    induction n with
    | zero =>
      exact foldCycles_projective_above31 A (A.upper+1-(0:ℤ)) (by omega)
    | succ n ih =>
      have he : A.upper+1-(n.succ:ℤ)+1 = A.upper+1-(n:ℤ) := by omega
      have hp : Module.Projective R (foldCycles31 A (A.upper+1-(n.succ:ℤ)+1)) := by
        rw [he]
        exact ih
      exact foldCycles_projective_step31 A ha (A.upper+1-(n.succ:ℤ)) (hA _) hp
  by_cases h : A.upper < i
  · exact foldCycles_projective_above31 A i h
  · let n : ℕ := (A.upper+1-i).toNat
    have he : A.upper+1-(n:ℤ)=i := by dsimp only [n]; omega
    exact Eq.mp (congrArg (fun d : ℤ => Module.Projective R (foldCycles31 A d)) he) (aux n)

#print axioms foldToNextCycle_surj31
#print axioms foldCycleDrop_retract31
#print axioms foldCycles_projective_step31
#print axioms foldCycles_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
