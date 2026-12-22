import HigherReconstruction.DiagonalBRTVSYStalkGenericTransition
import HigherReconstruction.DiagonalBRTVSYStalkHZeroIngress

/-!
# The true first map agrees with the fixed closed-stalk ingress

This verifies an equality of whole outgoing maps on the literal
stage-zero carrier. It does not take cohomology or build the colimit.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericZeroIngress

open scoped BigOperators

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

private theorem raw_zero (g : GenericRaw.RowAt k M N 0 0)
    (w : Fin 1 → R) (x : stage k M 0) :
    GenericRaw.raw k 0 0 g w x =
      -(StalkStages.acts k N 0 (w 0) (g x)) + g (action k M (w 0) x) := by
  change -(StalkStages.acts k N 0 (w 0) (g (GenericRaw.pack k M 0 (Fin.tail w) x))) +
    (∑ i : Fin 0, GenericRaw.eps k i.val • g (GenericRaw.pack k M 0 (GenericRaw.merge 0 i w) x)) +
    GenericRaw.eps k 0 • g (GenericRaw.actedWord k M 0 w x) = _
  simp only [GenericRaw.pack, GenericRaw.actedWord, LinearMap.id_apply, Fin.sum_univ_zero,
    add_zero, GenericRaw.eps_zero, one_smul]

/-- The actual normalized outgoing differential at stage zero is the
already verified commutator defining the actual stalk cycle. -/
theorem dZero_start :
    GenericTransition.dZero k M (N:=N) 0 = outgoingZero k (M:=M) (N:=N) := by
  apply LinearMap.ext
  intro g
  change GenericTensorDescend.coface k R M 0 0 g = outgoingZero k g
  apply GenericTensorDescend.ext_packed k R M (stage k N 0) 1
  intro w x
  rw [GenericTensorDescend.coface_pure, raw_zero, GenericRaw.pack_succ]
  change -(action k N (w 0) (g x)) + g (action k M (w 0) x) =
    g (action k M (w 0) x) - action k N (w 0) (g x)
  abel

theorem dZero_at_actual (f : M.M →ₗ[R] N.M) :
    GenericTransition.dZero k M (N:=N) 0 (atZero k f) = 0 := by
  rw [dZero_start]
  exact first_closed k f

#print axioms dZero_start
#print axioms dZero_at_actual

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericZeroIngress
end
