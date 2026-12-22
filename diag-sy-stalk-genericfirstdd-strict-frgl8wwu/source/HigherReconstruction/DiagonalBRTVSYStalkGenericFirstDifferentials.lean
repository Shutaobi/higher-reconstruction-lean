import HigherReconstruction.DiagonalBRTVSYStalkGenericTransition
import HigherReconstruction.DiagonalBRTVSYStalkIncomingOneSquare

/-!
# The genuine first d² identity for the new normalized cofaces

Both generic maps are identified on the literal stage-one objects with
the already proved first incoming and outgoing maps. This establishes
the actual first composition, not a substitute model or later square.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFirstDifferentials

open scoped BigOperators TensorProduct

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

private theorem raw_nil (t : ℕ) (g : GenericRaw.RowAt k M N 0 t)
    (w : Fin 1 → R) (x : stage k M 0) :
    GenericRaw.raw k 0 t g w x =
      -(StalkStages.acts k N t (w 0) (g x)) + g (action k M (w 0) x) := by
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M 0 (Fin.tail w) x))) +
    (∑ i : Fin 0, GenericRaw.eps k i.val • g (GenericRaw.pack k M 0 (GenericRaw.merge 0 i w) x)) +
    GenericRaw.eps k 0 • g (GenericRaw.actedWord k M 0 w x) = _
  simp only [GenericRaw.pack, GenericRaw.actedWord, LinearMap.id_apply, Fin.sum_univ_zero,
    add_zero, GenericRaw.eps_zero, one_smul]

private theorem raw_one (t : ℕ) (g : GenericRaw.RowAt k M N 1 t)
    (w : Fin 2 → R) (x : stage k M 0) :
    GenericRaw.raw k 1 t g w x =
      -(StalkStages.acts k N t (w 0) (g (letter k ((Fin.tail w) 0) ⊗ₜ[k] x))) +
        g (letter k (w 0 * (Fin.tail w) 0) ⊗ₜ[k] x) -
        g (letter k (w 0) ⊗ₜ[k] action k M ((Fin.tail w) 0) x) := by
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M 1 (Fin.tail w) x))) +
    (∑ i : Fin 1, GenericRaw.eps k i.val • g (GenericRaw.pack k M 1 (GenericRaw.merge 1 i w) x)) +
    GenericRaw.eps k 1 • g (GenericRaw.actedWord k M 1 w x) = _
  have hm : GenericRaw.merge 1 0 w =
      Fin.cons (w 0 * (Fin.tail w) 0) (Fin.tail (Fin.tail w)) := rfl
  have hs : GenericRaw.eps k 1 = -(1 : k) := by
    calc
      _ = -GenericRaw.eps k 0 := GenericRaw.eps_succ k 0
      _ = _ := congrArg Neg.neg (GenericRaw.eps_zero k)
  rw [Fin.sum_univ_one, hm, Fin.val_zero, GenericRaw.eps_zero, one_smul, GenericRaw.pack_cons,
    hs, neg_smul, one_smul]
  exact (sub_eq_add_neg _ _).symm

theorem incoming_match :
    GenericTransition.dMinus k M (N:=N) 0 = ExteriorOne.incomingOne k := by
  apply LinearMap.ext
  intro g
  change -(GenericTensorDescend.coface k R M 0 1 g) = ExteriorOne.incomingOne k g
  apply GenericTensorDescend.ext_packed k R M (stage k N 1) 1
  intro w x
  rw [LinearMap.neg_apply, GenericTensorDescend.coface_pure, raw_nil, StalkStages.acts_one]
  change -(-(OmegaKernel.actualActionLinear k R N (w 0) (g x)) + g (action k M (w 0) x)) =
    ExteriorOne.incomingOne k g (letter k (w 0) ⊗ₜ[k] x)
  rw [ExteriorOne.incomingOne_pure]
  abel

theorem outgoing_match :
    GenericTransition.dZero k M (N:=N) 1 = ExteriorOne.outgoingOne k := by
  apply LinearMap.ext
  intro g
  change GenericTensorDescend.coface k R M 1 1 g = ExteriorOne.differential k g
  apply GenericTensorDescend.ext_packed k R M (stage k N 1) 2
  intro w x
  rw [GenericTensorDescend.coface_pure, raw_one, StalkStages.acts_one]
  change -(OmegaKernel.actualActionLinear k R N (w 0)
        (g (letter k ((Fin.tail w) 0) ⊗ₜ[k] x))) +
      g (letter k (w 0 * (Fin.tail w) 0) ⊗ₜ[k] x) -
      g (letter k (w 0) ⊗ₜ[k] action k M ((Fin.tail w) 0) x) =
        ExteriorOne.differential k g (letter k (w 0) ⊗ₜ[k] (letter k ((Fin.tail w) 0) ⊗ₜ[k] x))
  rw [ExteriorOne.differential_pure]

/-- The actual normalized composition at target stage one. -/
theorem first_dd :
    (GenericTransition.dZero k M (N:=N) 1).comp (GenericTransition.dMinus k M 0) = 0 := by
  rw [outgoing_match, incoming_match]
  exact ExteriorOne.first_boundary_square k (M:=M) (N:=N)

#print axioms incoming_match
#print axioms outgoing_match
#print axioms first_dd

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFirstDifferentials
end
