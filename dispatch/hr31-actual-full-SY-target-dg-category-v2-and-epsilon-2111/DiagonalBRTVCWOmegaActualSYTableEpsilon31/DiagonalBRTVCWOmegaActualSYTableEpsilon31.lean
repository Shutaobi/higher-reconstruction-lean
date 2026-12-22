import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTable31
import HigherReconstruction.DiagonalBRTVCWNativePerfectFullEpsilon31

/-! The actual full SY dg table already constructed admits the
literal native perfect contracting generator on each labelled
native perfect object. The field is proved by the exact original
boundary Θ(id), with the same named CW73 input. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31 nativePerfect_full_epsilon31 nativePerfect_full_epsilon_d31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def actualSYNativePerfectEpsilon31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A : BoundedCoh R) (hA : nativePerfectK31 R A) :
    ((actualSYTable31 k (R:=R)).hom A A).X (-1) :=
  nativePerfect_full_epsilon31 k R hCW A hA

theorem actualSYNativePerfectEpsilon_d31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A : BoundedCoh R) (hA : nativePerfectK31 R A) :
    ((actualSYTable31 k (R:=R)).hom A A).d (-1) (actualSYNativePerfectEpsilon31 k hCW A hA) =
      (show ((actualSYTable31 k (R:=R)).hom A A).X ((-1 : ℤ)+1) from (actualSYTable31 k (R:=R)).id A) :=
  nativePerfect_full_epsilon_d31 k R hCW A hA

#print axioms actualSYNativePerfectEpsilon_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
