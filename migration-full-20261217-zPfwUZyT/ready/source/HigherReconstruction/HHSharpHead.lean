import HigherReconstruction.HHSharpSharpness
import HigherReconstruction.HHSharpCenter
import HigherReconstruction.HHPrimitiveCohomHead

/-!
# Negative control for the literal two-sided radical head

No finiteness, artinianity or residue-field conditions enter the elementary
argument: one left radical element acting surjectively suffices. The right
action on cohomology is still the actual one.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHSemi HigherReconstruction.HHPrimitive

namespace Rad

variable (q : Presents P) (i : ℤ)

theorem zero_head (r : R) (jr : r ∈ Ring.jacobson R)
    (h : ∀ y : q.Graded i, ∃ x : q.Graded i, r • x = y) :
    letI := cohomModule q i
    Subsingleton (Head k R (Cohom P i)) := by
  letI := cohomModule q i
  let J := bimRad k R (Cohom P i)
  have z (x : Cohom P i) : J.mkQ x = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    obtain ⟨y,hy⟩ := h x
    exact Submodule.subset_span (s := radGenerators k R (Cohom P i))
      ⟨r,jr,y,.inl (hy.symm.trans (q.env_left i r y).symm)⟩
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := J.mkQ_surjective x
  obtain ⟨b,rfl⟩ := J.mkQ_surjective y
  exact (z a).trans (z b).symm

variable {B T : Type u} [Ring T] [Algebra k T] {N : Model k B R} {P' : DGSide N T}
  (q' : Presents P')

theorem same_head (r : R) (jr : r ∈ Ring.jacobson R)
    (h : ∀ y : q.Graded i, ∃ x : q.Graded i, r • x = y)
    (h' : ∀ y : q'.Graded i, ∃ x : q'.Graded i, r • x = y) :
    SameHead q q' i := by
  letI := cohomModule q i
  letI := cohomModule q' i
  haveI := zero_head q i r jr h
  haveI := zero_head q' i r jr h'
  exact ⟨LinearEquiv.ofBijective (0 : Head k R (Cohom P i) →ₗ[Env k R] Head k R (Cohom P' i))
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩

theorem distinct (z : Subsingleton (q.Graded i)) (a : Nontrivial (q'.Graded i)) :
    ¬ SameLayer q q' i := by
  letI := cohomModule q i
  letI := cohomModule q' i
  rintro ⟨e⟩
  obtain ⟨x,y,ne⟩ := a.exists_pair_ne
  exact ne (e.symm.injective (z.elim _ _))

end Rad

namespace Laurent
variable (k) (d : ℤ) (hd : 2 ≤ d)

theorem jacobson : Ring.jacobson (O k) = maximal k := by
  letI := local_ring k
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact le_antisymm (sInf_le (show (maximal k).IsMaximal from inferInstance))
    (le_sInf fun _ h => (IsLocalRing.eq_maximalIdeal h).symm.le)

theorem parameter_radical : t k ∈ Ring.jacobson (O k) := by
  rw [jacobson,maximal_iff,residue_t]

end Laurent

end HigherReconstruction.HHSharp
