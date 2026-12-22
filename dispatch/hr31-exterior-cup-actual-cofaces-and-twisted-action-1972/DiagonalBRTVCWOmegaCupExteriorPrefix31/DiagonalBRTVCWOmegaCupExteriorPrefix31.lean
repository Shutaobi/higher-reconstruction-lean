import HigherReconstruction.DiagonalBRTVCWOmegaCupRowLinear31
import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixRead31
import HigherReconstruction.DiagonalBRTVSYStalkGenericTransition

/-! An arbitrary real tensor prefix contributes precisely
`(-1)^n` to the actual normalized coface. Its domain reindexing
is only `(p+1)+n=(p+n)+1`, not a tensor permutation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert prepend eps eps_zero eps_succ)
open GenericTensorDescend (coface ext_packed)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p t : ℕ}

theorem prefixRow_coface31 (g : RowAt k M N p t) (n : ℕ) :
    coface k R M (p+n) (t+n) (prefixRow31 k g n) =
      eps k n • (prefixRow31 k (coface k R M p t g) n).comp
        (arityCast31 k M (prefixAritySwap31 p n).symm) := by
  induction n with
  | zero =>
    change coface k R M p t g =
      eps k 0 • (coface k R M p t g).comp (arityCast31 k M (rfl : p+1 = p+1))
    rw [eps_zero,one_smul,arityCast_refl31,LinearMap.comp_id]
  | succ n ih =>
    apply ext_packed k R M (stage k N (t+(n+1))) (((p+n)+1)+1)
    intro w x
    rw [GenericRaw.pack_succ]
    let a := w 0
    let y := GenericRaw.pack k M ((p+n)+1) (Fin.tail w) x
    let co := coface k R M p t g
    have ha : coface k R M ((p+n)+1) ((t+n)+1) (prepend k (p+n) (t+n) (prefixRow31 k g n)) =
        -(prepend k ((p+n)+1) (t+n) (coface k R M (p+n) (t+n) (prefixRow31 k g n))) :=
      LinearMap.congr_fun (GenericTransition.unsigned_anti k M (N:=N) (p+n) (t+n))
        (prefixRow31 k g n)
    have hc : arityCast31 k M (prefixAritySwap31 p (n+1)).symm (insert k M ((p+n)+1) a y) =
        insert k M ((p+1)+n) a (arityCast31 k M (prefixAritySwap31 p n).symm y) :=
      arityCast_insert31 k M (prefixAritySwap31 p n).symm a y
    have hr :
        coface k R M (p+n) (t+n) (prefixRow31 k g n) y =
          eps k n • prefixRow31 k co n (arityCast31 k M (prefixAritySwap31 p n).symm y) :=
      LinearMap.congr_fun ih y
    change coface k R M ((p+n)+1) ((t+n)+1) (prepend k (p+n) (t+n) (prefixRow31 k g n))
        (insert k M ((p+n)+1) a y) =
      eps k (n+1) • prefixRow31 k co (n+1)
        (arityCast31 k M (prefixAritySwap31 p (n+1)).symm (insert k M ((p+n)+1) a y))
    rw [ha,LinearMap.neg_apply,GenericRaw.prepend_pure,hr,hc,prefixRow_insert31,
      eps_succ,map_smul,neg_smul]

#print axioms prefixRow_coface31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
