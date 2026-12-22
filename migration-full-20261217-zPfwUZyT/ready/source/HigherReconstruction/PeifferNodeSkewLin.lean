import HigherReconstruction.PeifferNodeReflexive

/-! # R-linear skew coordinates for the actual End ring -/
noncomputable section
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000
namespace HigherReconstruction.ResidueDual.Node.Reflection
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)
variable [NeZero (2:k)]

def coord : (S × S) →ₗ[r.base] r.E where
  toFun := r.both
  map_add' p q := by
    apply LinearMap.ext
    intro v
    apply r.split.injective
    rw [LinearMap.add_apply,map_add,both_apply,both_apply,both_apply]
    simp only [Prod.fst_add,Prod.snd_add,add_mul]
    abel
  map_smul' a p := by
    apply LinearMap.ext
    intro v
    apply r.split.injective
    rw [LinearMap.smul_apply,map_smul,both_apply,both_apply]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,smul_add,RingHom.id_apply]

variable {r}
def coordinateEquiv (P : r.Axes) :
    (S × S) ≃ₗ[r.base] r.E := LinearEquiv.ofBijective r.coord ⟨both_inj P,both_surj P⟩

theorem coordinate_apply (P : r.Axes) (a b : S) (v : r.V) :
    r.split (coordinateEquiv P (a,b) v) = a*r.split v+b*r.σ (r.split v) :=
  r.both_apply _ _

#print axioms coordinateEquiv
end HigherReconstruction.ResidueDual.Node.Reflection
