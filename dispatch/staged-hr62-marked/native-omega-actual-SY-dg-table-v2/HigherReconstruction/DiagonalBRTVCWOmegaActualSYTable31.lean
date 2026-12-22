import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTableOperations31
import HigherReconstruction.DiagonalBRTVCWOmegaCupOrdinaryFull31

/-! All native bounded labels in the literal full CW singular
Yoneda dg table. The operations are the original checked all-arity
d, cup, genuine degree-zero Θ identity, and all-grade units. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open DiagonalTower (Chain)
open BoundedSingularHom (cochain thetaCycle)
open PointRecovery.Morita (Table)
open BoundedSingularPre (preLimit)
open BoundedSingularPostStage (postLimit31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def actualSYTable31 : Table.{u,u,u+1} k (BoundedCoh R) where
  hom := cochain k
  id A := (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val
  m e := actualSYTableM31 k e
  closed A := (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).property
  unit := by
    intro A B p x
    constructor
    · exact (actualSYTableM31_apply k (A:=A) (B:=B) (C:=B) (p:=0) (q:=p) (zero_add p)
        (thetaCycle k (A:=B) (B:=B) (Chain.id B.cochain)).val x).trans
        ((boundedCupFull_postTheta31 k p x (Chain.id B.cochain)).trans
          (boundedCupOrdinary_postId31 k A B p x))
    · exact (actualSYTableM31_apply k (A:=A) (B:=A) (C:=B) (p:=p) (q:=0) (add_zero p)
        x (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val).trans
        ((boundedCupFull_preTheta31 k p (Chain.id A.cochain) x).trans
          (boundedCupOrdinary_preId31 k A B p x))
  assoc := by
    intro A B C D p q r n t e h x y z
    exact actualSYTableM31_assoc k e h x y z
  leibniz := by
    intro A B C p q n e x y
    exact actualSYTableM31_leibniz k e x y

#print axioms actualSYTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
