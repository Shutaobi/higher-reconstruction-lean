import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorActsPackTail31
import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixRead31
import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-! On all normalized tensor rows, with no assumption of R-linearity
of g, the coface on one inserted raw letter is the ordinary
commutator with the genuine twisted Ω actions at its two endpoints.
The assertion on arbitrary tensors follows from the original packed
extensionality, not from discarding positive arities. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert merge actedWord eps)
open GenericTensorDescend (coface coface_pure ext_packed)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p t : ℕ}

theorem coface_twisted_commutator31 (g : RowAt k M N p t) (a : R) :
    (coface k R M p t g).comp (insert k M p a) =
      g.comp (StalkStages.acts k M p a) - (StalkStages.acts k N t a).comp g := by
  apply ext_packed k R M (stage k N t) p
  intro w x
  change coface k R M p t g (insert k M p a (GenericRaw.pack k M p w x)) =
    g (StalkStages.acts k M p a (GenericRaw.pack k M p w x)) - StalkStages.acts k N t a (g (GenericRaw.pack k M p w x))
  rw [← GenericRaw.pack_cons,coface_pure,acts_packed_coface_tail31]
  change -(StalkStages.acts k N t a (g (GenericRaw.pack k M p w x))) +
    (∑ i : Fin p, eps k i.val • g (GenericRaw.pack k M p (merge p i (Fin.cons a w)) x)) +
      eps k p • g (actedWord k M p (Fin.cons a w) x) = _
  simp only [map_add,map_sum,map_smul]
  abel

theorem coface_twisted_commutator_apply31 (g : RowAt k M N p t) (a : R) (x : stage k M p) :
    coface k R M p t g (insert k M p a x) =
      g (StalkStages.acts k M p a x) - StalkStages.acts k N t a (g x) :=
  LinearMap.congr_fun (coface_twisted_commutator31 k g a) x

theorem arityCast_acts_apply31 (M : Coh R) {n n' : ℕ} (e : n = n')
    (a : R) (x : stage k M n) :
    arityCast31 k M e (StalkStages.acts k M n a x) =
      StalkStages.acts k M n' a (arityCast31 k M e x) := by
  cases e
  simp only [arityCast_refl31,LinearMap.id_apply]

#print axioms coface_twisted_commutator31
#print axioms coface_twisted_commutator_apply31
#print axioms arityCast_acts_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
