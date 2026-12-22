import HigherReconstruction.DGClosedLaws
import HigherReconstruction.OGCarrier

/-!
# Internal direct sums for the three ordinary carriers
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
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Ordinary
variable {G : Grading k V} {H : Grading k W}

def extract (A : Discrete k V) (n : ℤ) : Module.End k (Dual k V) :=
  transpose (A.proj n)

theorem extract_same {n : ℤ} {x : Dual k V} (hx : x ∈ A.pc.C n) : extract A n x = x :=
  LinearMap.ext (fun y => (A.pc_mem.mp hx y).symm)

theorem extract_other {n m : ℤ} {x : Dual k V} (hne : m ≠ n) (hx : x ∈ A.pc.C m) :
    extract A n x = 0 := LinearMap.ext (fun y => hx n hne.symm _ (A.image n y))

theorem coeff_direct (A : Discrete k V) : DirectSum.IsInternal (part A.pc) :=
  ind_of_separation _ (fun n => ⟨extract A n,fun _ hx => extract_same hx,
    fun _ h _ hx => extract_other h hx⟩)

def cutDegree (P : Pieces k) (n : ℤ) : Module.End k P.Total :=
  LinearMap.pi (fun i => (extract (P.word i).data n).comp (LinearMap.proj i))

theorem words_direct (D : Pointed A) : DirectSum.IsInternal (part D.bar) := by
  apply ind_of_separation
  intro n
  refine ⟨cutDegree D.corners.pieces n,?_,?_⟩
  · intro x hx;funext i;exact extract_same (hx i)
  · intro m h x hx;funext i;exact extract_other h (hx i)

theorem words_negative (D : Pointed A) {n : ℤ} {x : D.corners.pieces.Total}
    (hn : 0<n) (hx : x∈D.bar.C n) : x=0 := by
  funext i
  exact (D.corners.pieces.word i).data.pc_nonpos hn (hx i)

open HigherReconstruction.CompletedQuotient
namespace Surviving
variable {D : Pointed A} {I J : Type u} {q : GradedQuiver I J} {e : I}
  (M : Path.Model q e D)

theorem extend_grade {n : ℤ} {x : q.Miss e → k} (hx : x∈M.deleted.C n) :
    M.extend x ∈ A.pc.C n := by
  apply (M.path_grade _ n).mpr
  intro p hp
  rw [M.extend_apply]
  split
  · rfl
  · exact (M.deleted_grade _ n).mp hx _ hp

theorem direct : DirectSum.IsInternal (part M.deleted) := by
  apply ind_of_separation;intro n
  refine ⟨M.select.comp ((extract A n).comp M.extend),?_,?_⟩
  · intro x hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,extract_same (extend_grade M hx),M.select_extend]
  · intro m h x hx
    rw [LinearMap.comp_apply,LinearMap.comp_apply,extract_other h (extend_grade M hx),map_zero]

theorem negative {n : ℤ} {x : q.Miss e → k} (hn : 0<n) (hx : x∈M.deleted.C n) : x=0 := by
  obtain ⟨f,hf,rfl⟩ := hx
  rw [A.pc_nonpos hn hf,map_zero]

#print axioms direct
#print axioms words_direct
#print axioms coeff_direct
end Surviving
end Ordinary
end HigherReconstruction.PCDual
