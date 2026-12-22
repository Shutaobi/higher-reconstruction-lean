import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixRead31
import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-! The genuine normalized exterior differential on arity zero and
the literal unsigned extension of a zero-arity row. The output
stage is arbitrary. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open GenericTensorDescend (coface coface_pure)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {t : ℕ}

theorem coface_zero_stage_apply31 (g : RowAt k M N 0 t) (a : R) (x : stage k M 0) :
    coface k R M 0 t g (insert k M 0 a x) =
      g (StalkStages.acts k M 0 a x) - StalkStages.acts k N t a (g x) := by
  let w : Fin 1 → R := Fin.cons a Fin.elim0
  have hw : w 0 = a := rfl
  have hp : GenericRaw.pack k M 1 w x = insert k M 0 a x :=
    GenericRaw.pack_cons k M 0 a Fin.elim0 x
  calc
    _ = GenericRaw.raw k 0 t g w x :=
      (congrArg (coface k R M 0 t g) hp).symm.trans (coface_pure k R M 0 t g w x)
    _ = _ := by
      change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M 0 (Fin.tail w) x))) +
        (∑ i : Fin 0, GenericRaw.eps k i.val • g (GenericRaw.pack k M 0 (GenericRaw.merge 0 i w) x)) +
        GenericRaw.eps k 0 • g (GenericRaw.actedWord k M 0 w x) = _
      simp only [GenericRaw.pack,GenericRaw.actedWord,LinearMap.id_apply,Fin.sum_univ_zero,
        add_zero,GenericRaw.eps_zero,one_smul,hw]
      change -(StalkStages.acts k N t a (g x)) + g (StalkStages.acts k M 0 a x) = _
      abel

def prefixZeroMap31 (g : RowAt k M N 0 t) (n : ℕ) :
    stage k M n →ₗ[k] stage k N (t+n) :=
  (prefixRow31 k g n).comp (arityCast31 k M (Nat.zero_add n).symm)

theorem prefixZeroMap_insert31 (g : RowAt k M N 0 t) (n : ℕ) (a : R) (x : stage k M n) :
    prefixZeroMap31 k g (n+1) (insert k M n a x) =
      insert k N (t+n) a (prefixZeroMap31 k g n x) := by
  have h : arityCast31 k M (Nat.zero_add (n+1)).symm (insert k M n a x) =
      insert k M (0+n) a (arityCast31 k M (Nat.zero_add n).symm x) :=
    arityCast_insert31 k M (Nat.zero_add n).symm a x
  change prefixRow31 k g (n+1)
    (arityCast31 k M (Nat.zero_add (n+1)).symm (insert k M n a x)) = _
  rw [h,prefixRow_insert31]
  rfl

#print axioms coface_zero_stage_apply31
#print axioms prefixZeroMap_insert31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
