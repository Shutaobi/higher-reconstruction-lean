import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorSignedCut31

/-! The signed outer equation holds as an equality of maps on the
entire true normalized tensor space. The shift of the left arity
is recorded by exactly the native length cast. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open GenericTensorDescend (coface ext_packed)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem cupRow_exterior_leibniz_linear31 (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    exteriorSign k (r+s) • coface k R M (p+m) (t+uₒ) (cupRow31 k r s f g) =
      (show RowAt k M P ((p+m)+1) (t+uₒ) from
        cupRow31 k (M:=M) (N:=N) (P:=P) (p:=p) (m:=m+1) (t:=t) (uₒ:=uₒ)
          r (s+1) f (exteriorSign k s • coface k R N m uₒ g)) +
      exteriorSign k s •
        (cupRow31 k (r+1) s (exteriorSign k r • coface k R M p t f) g).comp
          (arityCast31 k M (prefixAritySwap31 p m).symm) := by
  apply ext_packed k R M (stage k P (t+uₒ)) ((p+m)+1)
  intro w x
  rw [GenericRaw.pack_succ]
  exact cupRow_exterior_leibniz31 k r s f g (w 0)
    (GenericRaw.pack k M (p+m) (Fin.tail w) x)

#print axioms cupRow_exterior_leibniz_linear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
