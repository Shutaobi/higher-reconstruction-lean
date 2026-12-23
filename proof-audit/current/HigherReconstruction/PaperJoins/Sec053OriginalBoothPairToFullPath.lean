import HigherReconstruction.PeifferEnhanced

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic
universe u v
variable {k Λ Λ' : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra k Λ']
variable (K : Cat.Perfect.{u,v} k) {W : HAdjoin.Data k Λ} {W' : HAdjoin.Data k Λ'}
variable {D D' : Cat.World.{u,v} k}

/-- For the two original W, W', take these *single-side* dg legs to be the
Booth functors on the indicated completed pair quotients.  In the NCCR
application D and D' are the respective enhanced singularity categories;
the H^0 marker stays on this same z. No cross-side comparison of categories,
ring isomorphism, contact equivalence or section 2.1 is an input. -/
theorem originalBoothPair_fullPath53
    (z : Zigzag (full W) (full W'))
    (sigmaA : Cat.Path (K.model (full W)).Z D)
    (sigmaB : Cat.Path (K.model (full W')).Z D') : Nonempty (Cat.Path D D') := by
  obtain ⟨p, hp⟩ := K.along z
  obtain ⟨q⟩ := p.localize (K.model (full W)) (K.model (full W')) hp
  exact ⟨sigmaA.symm.comp (q.comp sigmaB)⟩

#print axioms originalBoothPair_fullPath53
end HigherReconstruction.PeifferBar.Adjoined
