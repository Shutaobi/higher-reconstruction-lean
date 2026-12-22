import HigherReconstruction.DiagonalBRTVLiteralClosedOddShiftInclNatural21
import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31
import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeDegrees31

/-! One actual closed a gives a strict map of the literal signed j-cones.
Use the existing native cone square with zero homotopy. The two blocks are
the original odd-on-free map and the original Coker arrow shifted by one;
no cone equivalence, arbitrary homotopy or geometry is claimed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 150000

abbrev literalSignedShiftRowCone21 (Q : Z2.Label F) : BoundedCoh R :=
  ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.literalShiftFreeCoh31 Q.down)
    (literalShiftInclR31 s Q.down)

def literalSignedShiftRowConeMap21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    literalSignedShiftRowCone21 s Q ⟶ literalSignedShiftRowCone21 s T := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let J := s.literalShiftFreeCoh31 Q.down
  let K := s.literalShiftFreeCoh31 T.down
  let f : Chain (object A).cochain (object J).cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=J) (literalShiftInclR31 s Q.down)
  let f' : Chain (object B).cochain (object K).cochain :=
    SYStalk.StalkComplex.morphism (M:=B) (N:=K) (literalShiftInclR31 s T.down)
  let p : Chain (object A).cochain (object B).cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=B) (s.onLiteralClosedCoker31 a)
  let q : Chain (object J).cochain (object K).cochain :=
    SYStalk.StalkComplex.morphism (M:=J) (N:=K) (literalClosedOddFreeShiftMapR21 s a)
  have h (n : ℤ) (x : (object A).cochain.X n) :
      q.app n (f.app n x) = f'.app n (p.app n x) := by
    by_cases hn : n = 0
    · subst n
      exact literalSignedShiftIncl_closedOddMap_natural21 s a x
    · exact @Subsingleton.elim ((object K).cochain.X n)
        (SYStalk.StalkComplex.nonzero_degree_trivial K n hn) _ _
  refine nativeChainConeSquare31 (A:=object A) (B:=object J) (C:=object B) (D:=object K)
    f f' p q (fun _ => 0) ?_
  intro i x
  change q.app (i+1) (f.app (i+1) x) - f'.app (i+1) (p.app (i+1) x) =
    (object K).cochain.d i 0 + 0
  rw [h (i+1) x,sub_self,map_zero,add_zero]

theorem literalSignedShiftRowConeMap_app21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0)
    (n : ℤ) (z : (object (s.literalShiftFreeCoh31 Q.down)).cochain.X n)
    (x : (object (s.entryCok Q.down)).cochain.X (n+1)) :
    (show Chain (literalSignedShiftRowCone21 s Q).cochain (literalSignedShiftRowCone21 s T).cochain
      from literalSignedShiftRowConeMap21 s a).app n (z,x) =
      ((SYStalk.StalkComplex.morphism (M:=s.literalShiftFreeCoh31 Q.down)
          (N:=s.literalShiftFreeCoh31 T.down) (literalClosedOddFreeShiftMapR21 s a)).app n z,
        (SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
          (s.onLiteralClosedCoker31 a)).app (n+1) x) := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let J := s.literalShiftFreeCoh31 Q.down
  let K := s.literalShiftFreeCoh31 T.down
  let p : Chain (object A).cochain (object B).cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=B) (s.onLiteralClosedCoker31 a)
  let q : Chain (object J).cochain (object K).cochain :=
    SYStalk.StalkComplex.morphism (M:=J) (N:=K) (literalClosedOddFreeShiftMapR21 s a)
  change (q.app n z + 0, p.app (n+1) x) = (q.app n z,p.app (n+1) x)
  exact Prod.ext (add_zero _) rfl

#print axioms literalSignedShiftRowCone21
#print axioms literalSignedShiftRowConeMap21
#print axioms literalSignedShiftRowConeMap_app21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
