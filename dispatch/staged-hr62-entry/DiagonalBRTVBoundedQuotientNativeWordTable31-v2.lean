import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31Square
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWordLeibniz31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWordUnit31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientWordEpsilon31
import HigherReconstruction.DiagonalMoritaTable

/-! The actual finite-support Word on all lengths is a native dg table.
Its differential, composition, units and contractions are the same
checked operations, with degree-order transport only. No comparison
functor to the separately chosen original singularity model is supplied. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh DiagonalTower DiagonalWeights PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

def nativeWordCochain31 (A B : BoundedCoh R) : Cochain.{u,u+1} k where
  X := Word k K A B
  d := wordD31 k K (A:=A) (B:=B)
  dd i x := LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=B) i) x

private def nativeWordOrderedM31 {p q n : ℤ} (e : q+p=n) :
    Word k K B C p →ₗ[k] Word k K A B q →ₗ[k] Word k K A C n := by
  cases e
  exact concatWord31 k K (A:=A) (B:=B) (C:=C) q p

def nativeWordTableM31 {p q n : ℤ} (e : p+q=n) :
    Word k K B C p →ₗ[k] Word k K A B q →ₗ[k] Word k K A C n :=
  nativeWordOrderedM31 k K ((add_comm q p).trans e)

private theorem nativeWordOrderedM31_apply {p q n : ℤ} (e : q+p=n)
    (y : Word k K B C p) (x : Word k K A B q) :
    nativeWordOrderedM31 k K e y x =
      concatWordTransport31 k K (A:=A) (B:=C) e (concatWord31 k K q p y x) := by
  cases e
  rfl

theorem nativeWordTableM31_apply {p q n : ℤ} (e : p+q=n)
    (y : Word k K B C p) (x : Word k K A B q) :
    nativeWordTableM31 k K e y x =
      concatWordTransport31 k K (A:=A) (B:=C) ((add_comm q p).trans e) (concatWord31 k K q p y x) :=
  nativeWordOrderedM31_apply k K ((add_comm q p).trans e) y x

private theorem nativeWordTransport31_comp {p q r : ℤ} (e : p=q) (h : q=r) (x : Word k K A B p) :
    concatWordTransport31 k K h (concatWordTransport31 k K e x) =
      concatWordTransport31 k K (e.trans h) x := by
  cases e
  cases h
  rfl

private theorem nativeWordTransport31_cast {p q : ℤ} (e : p=q) (x : Word k K A B p) :
    concatWordTransport31 k K e x = cast (congrArg (Word k K A B) e) x := by
  cases e
  rfl

private theorem nativeWordTransport31_d {p q : ℤ} (e : p=q) (x : Word k K A B p) :
    wordD31 k K (A:=A) (B:=B) q (concatWordTransport31 k K e x) =
      concatWordTransport31 k K (congrArg (fun n : ℤ => n+1) e) (wordD31 k K p x) := by
  cases e
  rfl

private theorem nativeWordConcat31_transport_y (p : ℤ) {q q' : ℤ} (e : q=q')
    (y : Word k K B C q) (x : Word k K A B p) :
    concatWord31 k K p q' (concatWordTransport31 k K e y) x =
      concatWordTransport31 k K (congrArg (fun t : ℤ => p+t) e) (concatWord31 k K p q y x) := by
  cases e
  rfl

private theorem nativeWordConcat31_transport_x (q : ℤ) {p p' : ℤ} (e : p=p')
    (y : Word k K B C q) (x : Word k K A B p) :
    concatWord31 k K p' q y (concatWordTransport31 k K e x) =
      concatWordTransport31 k K (congrArg (fun t : ℤ => t+q) e) (concatWord31 k K p q y x) := by
  cases e
  rfl

private theorem nativeWordScalarSign31 (q p : ℤ) (w : Word k K A B q) :
    degreeSign k p • w = DiagonalWeights.twist p w := by
  by_cases hp : p%2=0
  · rw [degreeSign, DiagonalWeights.twist, if_pos hp, if_pos hp, one_smul]
  · rw [degreeSign, DiagonalWeights.twist, if_neg hp, if_neg hp, neg_one_smul]

theorem nativeWordTableM31_assoc {p q r n t : ℤ} (e : p+q=n) (h : n+r=t)
    (x : Word k K C D p) (y : Word k K B C q) (z : Word k K A B r) :
    nativeWordTableM31 k K h (nativeWordTableM31 k K e x y) z =
      nativeWordTableM31 k K (show p+(q+r)=t by omega) x (nativeWordTableM31 k K rfl y z) := by
  subst n
  subst t
  simp only [nativeWordTableM31_apply, nativeWordConcat31_transport_y,
    nativeWordConcat31_transport_x, nativeWordTransport31_comp]
  rw [concatWord31_assoc k K (A:=A) (B:=B) (C:=C) (D:=D) r q p x y z,
    nativeWordTransport31_comp]

theorem nativeWordTableM31_leibniz {p q n : ℤ} (e : p+q=n)
    (x : Word k K B C p) (y : Word k K A B q) :
    wordD31 k K (A:=A) (B:=C) n (nativeWordTableM31 k K e x y) =
      nativeWordTableM31 k K (show p+1+q=n+1 by omega) (wordD31 k K p x) y +
        DiagonalWeights.twist p
          (nativeWordTableM31 k K (show p+(q+1)=n+1 by omega) x (wordD31 k K q y)) := by
  subst n
  simp only [nativeWordTableM31_apply, nativeWordTransport31_d]
  have hh := concatWord31_leibniz k K (A:=A) (B:=B) (C:=C) q p x y
  rw [← nativeWordTransport31_cast k K (A:=A) (B:=C) (concatInternalLeftDegree31 q p),
    ← nativeWordTransport31_cast k K (A:=A) (B:=C) (concatInternalRightDegree31 q p)] at hh
  rw [hh, map_add, map_smul]
  simp only [nativeWordTransport31_comp, nativeWordScalarSign31]

def nativeWordTable31 : Table.{u,u+1,u+1} k (BoundedCoh R) where
  hom := nativeWordCochain31 k K
  id A := zeroWord k K (idHom A)
  m e := nativeWordTableM31 k K e
  closed A := LinearMap.mem_ker.mp (wordZeroCycle31 k K (idHom A) (idHom_closed A)).property
  unit := by
    intro A B p x
    constructor
    · exact (nativeWordTableM31_apply k K (A:=A) (B:=B) (C:=B) (p:=0) (q:=p) (zero_add p)
        (zeroWord k K (idHom B)) x).trans (concatWord31_id_left k K (A:=A) (B:=B) p x)
    · exact (nativeWordTableM31_apply k K (A:=A) (B:=A) (C:=B) (p:=p) (q:=0) (add_zero p)
        x (zeroWord k K (idHom A))).trans (concatWord31_id_right k K (A:=A) (B:=B) p x)
  assoc := by
    intro A B C D p q r n t e h x y z
    exact nativeWordTableM31_assoc k K e h x y z
  leibniz := by
    intro A B C p q n e x y
    exact nativeWordTableM31_leibniz k K e x y

theorem nativeWordTable31_epsilon_d (A : BoundedCoh R) (hA : K A) :
    ((nativeWordTable31 k K).hom A A).d (-1) (epsilonWord31 k K A hA) =
      (show ((nativeWordTable31 k K).hom A A).X ((-1:ℤ)+1) from (nativeWordTable31 k K).id A) :=
  epsilonWord31_d_identity k K A hA

#print axioms nativeWordCochain31
#print axioms nativeWordTableM31_assoc
#print axioms nativeWordTableM31_leibniz
#print axioms nativeWordTable31
#print axioms nativeWordTable31_epsilon_d
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
