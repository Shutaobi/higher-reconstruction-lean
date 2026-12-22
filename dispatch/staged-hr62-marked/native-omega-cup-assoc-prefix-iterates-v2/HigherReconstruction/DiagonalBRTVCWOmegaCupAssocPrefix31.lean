import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixRead31
import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-! Iterating the actual left tensor prefix agrees with a single
prefix of summed length. Neither permutation of normalized tensor
letters nor an identification of independent endpoint labels. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open GenericTensorDescend (ext_packed)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p p' t t' : ℕ}

theorem prefixRow_transport31 (hp : p = p') (ht : t = t') (f : RowAt k M N p t) (n : ℕ) :
    prefixRow31 k ((arityCast31 k N ht).comp (f.comp (arityCast31 k M hp.symm))) n =
      (arityCast31 k N (congrArg (fun j : ℕ => j+n) ht)).comp
        ((prefixRow31 k f n).comp (arityCast31 k M (congrArg (fun j : ℕ => j+n) hp.symm))) := by
  cases hp
  cases ht
  simp only [arityCast_refl31,LinearMap.id_comp,LinearMap.comp_id]

theorem prefixRow_iterates31 (f : RowAt k M N p t) (m n : ℕ) :
    prefixRow31 k (prefixRow31 k f m) n =
      (arityCast31 k N (Nat.add_assoc t m n).symm).comp
        ((prefixRow31 k f (m+n)).comp (arityCast31 k M (Nat.add_assoc p m n))) := by
  induction n with
  | zero =>
    change prefixRow31 k f m =
      (arityCast31 k N (rfl : t+m=t+m)).comp
        ((prefixRow31 k f m).comp (arityCast31 k M (rfl : p+m=p+m)))
    rw [arityCast_refl31,arityCast_refl31,LinearMap.comp_id,LinearMap.id_comp]
  | succ n ih =>
    apply ext_packed k R M (stage k N ((t+m)+(n+1))) (((p+m)+n)+1)
    intro w x
    rw [GenericRaw.pack_succ]
    let a := w 0
    let y := GenericRaw.pack k M ((p+m)+n) (Fin.tail w) x
    have ha : arityCast31 k M (Nat.add_assoc p m (n+1)) (insert k M ((p+m)+n) a y) =
        insert k M (p+(m+n)) a (arityCast31 k M (Nat.add_assoc p m n) y) :=
      arityCast_insert31 k M (Nat.add_assoc p m n) a y
    have hb (z : stage k N (t+(m+n))) :
        arityCast31 k N (Nat.add_assoc t m (n+1)).symm (insert k N (t+(m+n)) a z) =
          insert k N ((t+m)+n) a (arityCast31 k N (Nat.add_assoc t m n).symm z) :=
      arityCast_insert31 k N (Nat.add_assoc t m n).symm a z
    change prefixRow31 k (prefixRow31 k f m) (n+1) (insert k M ((p+m)+n) a y) =
      arityCast31 k N (Nat.add_assoc t m (n+1)).symm
        (prefixRow31 k f ((m+n)+1) (arityCast31 k M (Nat.add_assoc p m (n+1))
          (insert k M ((p+m)+n) a y)))
    rw [prefixRow_insert31 k (prefixRow31 k f m) n,ha,prefixRow_insert31 k f (m+n),hb]
    exact congrArg (insert k N ((t+m)+n) a) (LinearMap.congr_fun ih y)

#print axioms prefixRow_transport31
#print axioms prefixRow_iterates31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
