import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-! In arity zero the actual normalized Chen--Wang exterior coface,
at any target Ω-stage, is the commutator with the actual twisted R
action. This is the arity-zero entrance for ordinary equivariant
maps into the full bar Hom, not just a fixed stalk representative. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityZero31
open scoped BigOperators
open GenericRaw (RowAt)
open GenericTensorDescend (coface coface_pure ext_packed)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

theorem coface_zero_evaluation31 (t : ℕ) (g : RowAt k M N 0 t)
    (w : Fin 1 → R) (x : stage k M 0) :
    coface k R M (N:=N) 0 t g (GenericRaw.pack k M 1 w x) =
      -(StalkStages.acts k N t (w 0) (g x)) + g (action k M (w 0) x) := by
  rw [coface_pure]
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M 0 (Fin.tail w) x))) +
    (∑ i : Fin 0, GenericRaw.eps k i.val • g (GenericRaw.pack k M 0 (GenericRaw.merge 0 i w) x)) +
    GenericRaw.eps k 0 • g (GenericRaw.actedWord k M 0 w x) = _
  simp only [GenericRaw.pack, GenericRaw.actedWord, LinearMap.id_apply, Fin.sum_univ_zero,
    add_zero, GenericRaw.eps_zero, one_smul]

theorem coface_zero_iff_acts31 (t : ℕ) (g : RowAt k M N 0 t) :
    coface k R M (N:=N) 0 t g = 0 ↔
      ∀ (r : R) (x : stage k M 0),
        g (action k M r x) = StalkStages.acts k N t r (g x) := by
  constructor
  · intro h r x
    have e := coface_zero_evaluation31 k t g (fun _ => r) x
    rw [h, LinearMap.zero_apply] at e
    calc
      _ = StalkStages.acts k N t r (g x) +
          (-(StalkStages.acts k N t r (g x)) + g (action k M r x)) := by abel
      _ = _ := by rw [← e, add_zero]
  · intro h
    apply ext_packed k R M (stage k N t) 1
    intro w x
    rw [coface_zero_evaluation31, h, neg_add_cancel, LinearMap.zero_apply]

#print axioms coface_zero_evaluation31
#print axioms coface_zero_iff_acts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityZero31
end
