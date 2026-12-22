import HigherReconstruction.PaperJoins.Sec025NativeHomotopyInnerSlots
import HigherReconstruction.PaperJoins.Sec025NativeAllBRead

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

private theorem faceNegativeShift25 (d : ℤ) :
    koszulSign k (d+(-1)) = -koszulSign k d := by
  rw [koszulSign_add]
  have e : koszulSign k (-1) = -1 := by norm_num [koszulSign]
  rw [e, mul_neg_one]

abbrev nativeFaceLift25 (a : A) : U.c.X (g a+1) :=
  Classical.choose (N.get (atom_grade g a))

theorem nativeFaceLiftEncode25 (a : A) :
    N.encode (g a+1) (N.nativeFaceLift25 a) = Finsupp.single a 1 :=
  Classical.choose_spec (N.get (atom_grade g a))

/-- The true unary Walk face, including the prefix sign and the unary
minus of RawDG.m. The published all-word slot is used at its own degree. -/
theorem nativeHit_inside25 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l r : List A) (a : A) {n : ℤ}
    (e : (N.nativeHomotopyWalk21 l).deg +
      ((g a+1-1)+(N.nativeHomotopyWalk21 r).deg) + (-1) + 1 = n) :
    N.encode n (Walk.inside h (N.nativeHomotopyWalk21 l) (N.nativeFaceLift25 a)
       (N.nativeHomotopyWalk21 r) e) = N.nativeHit25 h l [a] r := by
  have hn : (N.nativeHomotopyWalk21 l).deg +
      (((g a+1)+1-1)+(N.nativeHomotopyWalk21 r).deg) + (-1) = n := by omega
  cases hn
  have q := N.nativeHomotopyUnarySlot21 h hm l r (g a+1) (N.nativeFaceLift25 a)
  dsimp only at q
  rw [N.nativeFaceLiftEncode25] at q
  have sign : koszulSign k ((N.nativeHomotopyWalk21 l).deg+(-1)) =
      -koszulSign k (degree g l) := by
    rw [N.nativeHomotopyWalk_degree21]
    exact faceNegativeShift25 (k:=k) (degree g l)
  rw [Walk.inside, twist_as_sign (k:=k), map_neg, map_smul, sign, neg_smul, neg_neg]
  rw [nativeHit25, insertAt, map_smul, map_smul]
  exact congrArg (fun z : Letters k A => koszulSign k (degree g l) • z) q.symm

/-- The true binary Walk face, retaining the first internal degree and
crossing the prefix precisely once, on the very same split roster. -/
theorem nativeHit_collapse25 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l r : List A) (a b : A) {n : ℤ}
    (e : (N.nativeHomotopyWalk21 l).deg + ((g a+1-1) +
      ((g b+1-1)+(N.nativeHomotopyWalk21 r).deg)) + (-1)+1 = n) :
    N.encode n (Walk.collapse (L:=Table.single U) (d:=()) (p:=g a+1) (q:=g b+1) h
        (N.nativeHomotopyWalk21 l) (N.nativeFaceLift25 a)
        (N.nativeFaceLift25 b) (N.nativeHomotopyWalk21 r) e) =
      N.nativeHit25 h l [a,b] r := by
  have hn : (N.nativeHomotopyWalk21 l).deg +
      (((g a+1)+(g b+1)-1)+(N.nativeHomotopyWalk21 r).deg) + (-1) = n := by omega
  cases hn
  have q := N.nativeHomotopyBinarySlot21 h hm l r (g a+1) (g b+1)
    (N.nativeFaceLift25 a) (N.nativeFaceLift25 b)
  dsimp only at q
  rw [N.nativeFaceLiftEncode25, N.nativeFaceLiftEncode25] at q
  have ga : g a+1-1 = g a := by omega
  rw [ga] at q
  have sign : koszulSign k ((N.nativeHomotopyWalk21 l).deg+(-1)+(g a+1-1)) =
      -(koszulSign k (degree g l) * koszulSign k (g a)) := by
    rw [N.nativeHomotopyWalk_degree21,
      show degree g l+(-1)+(g a+1-1)=(degree g l+g a)+(-1) by omega,
      faceNegativeShift25 (k:=k), koszulSign_add]
  rw [Walk.collapse, twist_as_sign (k:=k), map_smul, sign]
  rw [nativeHit25, insertAt, map_smul, map_smul]
  change _ = koszulSign k (degree g l) • corestrict (N.nativeHomotopyOp21 h
    (word l * letter (koszulSign k (g a) • D.mul (Finsupp.single a 1) (Finsupp.single b 1)) * word r))
  rw [q]
  let z : Letters k A := N.encode _
    (Slot h (N.nativeHomotopyWalk21 l) (N.nativeHomotopyWalk21 r)
      (p:=(g a+1)+(g b+1)) rfl (U.m rfl (N.nativeFaceLift25 a) (N.nativeFaceLift25 b)))
  change (-(koszulSign k (degree g l)*koszulSign k (g a))) • z =
    koszulSign k (degree g l) • (-(koszulSign k (g a) • z))
  simp only [neg_smul, smul_neg, smul_smul]

#print axioms nativeHit_inside25
#print axioms nativeHit_collapse25
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
