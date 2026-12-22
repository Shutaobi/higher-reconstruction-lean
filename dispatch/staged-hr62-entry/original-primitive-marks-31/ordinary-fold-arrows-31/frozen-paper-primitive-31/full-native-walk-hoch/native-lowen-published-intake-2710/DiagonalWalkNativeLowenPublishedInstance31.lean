import HigherReconstruction.DiagonalWalkNativeHochTensorJacobiBridge31

/-! The external theorem is the ordinary *graded-quiver* brace Jacobi
identity for three arbitrary homogeneous tensor cochains.  Lowen,
arXiv:0707.2602, §§2.1–2.2, with §2.5 for the zero part.  The internal
application substitutes the literal native structural cochain, of
suspended degree 1, without assuming a theorem about its differential,
cycle quotient, canonical models, or any marked object. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {r p q : ℤ}
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 154000

def ordinaryTensorAd31 (A : NativeHochTensorCochains31 L (r+1))
    (F : NativeHochTensorCochains31 L (p+1)) : NativeHochTensorCochains31 L ((p+r)+1) :=
  (show r+p+1=(p+r)+1 from by omega) ▸ nativeHochTensorCommOp31 (p:=r) (q:=p) A F

def ordinaryTensorJacobiLeft31 (A : NativeHochTensorCochains31 L (r+1))
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    NativeHochTensorCochains31 L ((p+q+r)+1) :=
  (show (p+r)+q+1=(p+q+r)+1 from by omega) ▸
    nativeHochTensorCommOp31 (p:=p+r) (q:=q) (ordinaryTensorAd31 (r:=r) (p:=p) A F) G

def ordinaryTensorJacobiRight31 (A : NativeHochTensorCochains31 L (r+1))
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    NativeHochTensorCochains31 L ((p+q+r)+1) :=
  (show p+(q+r)+1=(p+q+r)+1 from by omega) ▸
    nativeHochTensorCommOp31 (p:=p) (q:=q+r) F (ordinaryTensorAd31 (r:=r) (p:=q) A G)

/-- The quoted ordinary graded-quiver input, independent of the dg
structure on this quiver: Jacobi for three homogeneous cochains.  The
degree used in the Koszul sign is the suspended degree. -/
def LiteralLowenSuspendedQuiverJacobi31 (L : Table.{u,max u v,w} k S) : Prop :=
  ∀ (r p q : ℤ) (A : NativeHochTensorCochains31 L (r+1))
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)),
    ordinaryTensorAd31 (r:=r) (p:=p+q) A (nativeHochTensorCommOp31 F G) =
      ordinaryTensorJacobiLeft31 A F G + twist (r*p) (ordinaryTensorJacobiRight31 A F G)

theorem LiteralLowenSuspendedQuiverJacobi31.atNativeMu (J : LiteralLowenSuspendedQuiverJacobi31 L) :
    LiteralOrdinaryTensorMuJacobi31 L := by
  intro p q F G
  have h := J 1 p q (nativeHochMuTensor31 L) F G
  simpa only [ordinaryTensorAd31,ordinaryTensorJacobiLeft31,ordinaryTensorJacobiRight31,
    nativeHochTensorAdMu31,nativeHochTensorJacobiL31,nativeHochTensorJacobiR31,one_mul] using h

def LiteralLowenSuspendedQuiverJacobi31.toExactLaw (J : LiteralLowenSuspendedQuiverJacobi31 L) :
    LiteralLowenMuLaw31 L :=
  J.atNativeMu.toNative.toExactLaw

#print axioms LiteralLowenSuspendedQuiverJacobi31.atNativeMu
#print axioms LiteralLowenSuspendedQuiverJacobi31.toExactLaw
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
