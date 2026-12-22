import HigherReconstruction.PCIdempotent
import HigherReconstruction.PeifferCorner

/-!
# The scalar comparison e Endₜ(G)e = T for any split rank-one corner
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open scoped Classical
universe u

open PCTensor.Words (scalar scalar_val)
variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (k : Type u) [Field k] [Algebra k T] [Module k G] [IsScalarTower k T G]
  (E : Corner T G)

theorem scalar_bijective : Function.Bijective (scalar T (E.data k)) := by
  constructor
  · intro x y h
    have e := congrArg (fun z => E.p (z.val (E.j 1))) h
    change E.p (x • E.j (E.p (E.j 1))) = E.p (y • E.j (E.p (E.j 1))) at e
    simpa only [E.split,map_smul,smul_eq_mul,mul_one] using e
  · intro z
    refine ⟨E.p (z.val (E.j 1)),Subtype.ext ?_⟩
    have l : z.val * E.e = z.val := z.property.1
    have r : E.e * z.val = z.val := z.property.2
    apply LinearMap.ext
    intro x
    change E.p (z.val (E.j 1)) • E.j (E.p x) = z.val x
    have l' := LinearMap.congr_fun l x
    have r' := LinearMap.congr_fun r (E.j 1)
    change z.val (E.j (E.p x)) = z.val x at l'
    change E.j (E.p (z.val (E.j 1))) = z.val (E.j 1) at r'
    have h : ∀ a, E.j a = a • E.j 1 := fun a => by rw [←map_smul,smul_eq_mul,mul_one]
    rw [← l',h (E.p x),map_smul,smul_comm,← h (E.p (z.val (E.j 1))),r']

#print axioms scalar_bijective
end HigherReconstruction.FiniteQuotient.Recognition
