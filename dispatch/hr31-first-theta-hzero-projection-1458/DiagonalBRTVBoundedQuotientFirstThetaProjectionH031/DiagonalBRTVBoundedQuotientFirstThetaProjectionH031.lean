import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalBRTVSYStalkFirstTheta
import HigherReconstruction.DiagonalMoritaCompose

/-!
The canonical ordinary projection from the actual first Yoneda closed
rows on the literal coherent stalks to H-zero of the given singularity
model. This only reads R-linear maps from true arity-zero cycles.
In particular it is neither a map to raw target cocycles nor an
assertion that the projection is faithful or a dg comparison exists.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalTower (Chain)
open SYStalk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {S : Category.{u,u,u+1} k} (P : Projection R S) {M N Q : Coh R}

def firstThetaProjectH031 :
    FirstTheta.Closed k M N →+ S.dg.Hom (P.atModule M) (P.atModule N) 0 where
  toFun a := P.fromMap (M:=M) (N:=N) (FirstTheta.read k a)
  map_zero' := by
    change P.fromMap (M:=M) (N:=N) (FirstTheta.read k (0 : FirstTheta.Closed k M N)) = 0
    have hread : FirstTheta.read k (0 : FirstTheta.Closed k M N) = 0 :=
      LinearMap.ext fun _ => rfl
    rw [hread, map_zero]
  map_add' a b := by
    change P.fromMap (M:=M) (N:=N) (FirstTheta.read k (a+b)) =
      P.fromMap (M:=M) (N:=N) (FirstTheta.read k a) +
        P.fromMap (M:=M) (N:=N) (FirstTheta.read k b)
    have hread : FirstTheta.read k (a+b) = FirstTheta.read k a + FirstTheta.read k b :=
      LinearMap.ext fun _ => rfl
    rw [hread, map_add]

theorem firstThetaProject_theta31 (f : M.M →ₗ[R] N.M) :
    firstThetaProjectH031 (M:=M) (N:=N) P (FirstTheta.thetaLinear k f) = P.fromMap (M:=M) (N:=N) f :=
  congrArg (fun a : M.M →ₗ[R] N.M => P.fromMap (M:=M) (N:=N) a)
    (FirstTheta.read_thetaLinear k f)

theorem firstThetaProject_id31 (M : Coh R) :
    firstThetaProjectH031 (M:=M) (N:=M) P (FirstTheta.identity k M) = S.dg.ident (P.atModule M) :=
  (firstThetaProject_theta31 P (LinearMap.id : M.M →ₗ[R] M.M)).trans (P.one M)

theorem firstThetaProject_comp31 (a : FirstTheta.Closed k M N) (b : FirstTheta.Closed k N Q) :
    firstThetaProjectH031 (M:=M) (N:=Q) P (FirstTheta.composition k a b) =
      S.dg.comp (zero_add (0:ℤ)) (firstThetaProjectH031 (M:=N) (N:=Q) P b)
        (firstThetaProjectH031 (M:=M) (N:=N) P a) :=
  (firstThetaProject_theta31 P ((FirstTheta.read k b).comp (FirstTheta.read k a))).trans
    (P.mul (M:=M) (N:=N) (T:=Q) (FirstTheta.read k a) (FirstTheta.read k b))

theorem firstThetaProject_chain31 (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    firstThetaProjectH031 (M:=M) (N:=N) P (FirstTheta.thetaChain k (M:=M) (N:=N) f) =
      P.fromMap (M:=M) (N:=N) (f.app 0) :=
  firstThetaProject_theta31 P (f.app 0)

#print axioms firstThetaProjectH031
#print axioms firstThetaProject_theta31
#print axioms firstThetaProject_id31
#print axioms firstThetaProject_comp31
#print axioms firstThetaProject_chain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
