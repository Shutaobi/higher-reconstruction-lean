import HigherReconstruction.DiagonalTensorFixed

/-! # Unbounded algebraic tensor over a field preserves quasi-isomorphisms -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}
    {C D E F : Cochain.{u,v} k}

open DiagonalEnriched

theorem quasi_of_cycles (f : Chain C D) (r : Chain D C)
    (he : trivialOnH (f.comp r)) (hi : trivialOnH (r.comp f)) : Quasi f := by
  constructor
  · intro n z hz
    obtain ⟨w,hw⟩ := (boundary_at _).mp ((fixed_iff _ _).mp (he _ z hz))
    change D.d n w = f.app (n+1) (r.app (n+1) z) - z at hw
    refine ⟨r.app _ z,by rw [r.comm,hz,map_zero],-w,?_⟩
    rw [map_neg,hw,← sub_eq_add_neg,sub_sub_cancel]
  · rintro n x hx ⟨w,hw⟩
    obtain ⟨a,ha⟩ := (boundary_at _).mp ((fixed_iff _ _).mp (hi _ x hx))
    change C.d n a = r.app (n+1) (f.app (n+1) x) - x at ha
    exact ⟨r.app n w-a,by rw [map_sub,r.comm,hw,ha,sub_sub_cancel]⟩

theorem induced_quasi {f : Chain C E} {g : Chain D F} (hf : Quasi f) (hg : Quasi g) :
    Quasi (induced f g) := by
  let r := reverse f hf
  let s := reverse g hg
  exact quasi_of_cycles _ (induced r s)
    (tensor_fixed r s f g (fixed_target f hf) (fixed_target g hg))
    (tensor_fixed f g r s (fixed_source f hf) (fixed_source g hg))

#print axioms quasi_of_cycles
#print axioms induced_quasi
end
end HigherReconstruction.DiagonalTensor
