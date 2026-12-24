import HigherReconstruction.PaperJoins.Sec033ActualFoldedParityCommonCountablePacket
import HigherReconstruction.HHBarUnfoldBinary

/-! From a common minimal parity algebra over a field and strict quasi-morphisms
into the two actual folded dg algebras to the coefficient packet.
This is the reverse of reading a stored packet as native data: all word outputs
start in the actual folded degree fibres; no coefficient-packet existence,
right/contact equivalence, inverse matrices, or scalar-change hypothesis is used.
The Leibniz identity below is compared in the faithful ambient space by the
literal inclusion of each native fibre. The odd differential and odd/odd
product use the actual inverse of the degree-two periodicity map. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open Characteristic.K.HExt.KoszulModel
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v v' w
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

section Algebra
variable {k : Type u} [Field k] {A : Type w} {g : A → ℤ} {p : A} {m : Ops k A}

structure NativeParityBarMinimal33 (g : A→ℤ) (p : A) (m : Ops k A) : Prop where
  noCurvature : m []=0
  minimal : ∀ i,m [i]=0
  degree : Characteristic.Unfold.Parity g g 1 m
  codiff : (insertionBar g m).comp (insertionBar g m)=0
  unit : Characteristic.Unfold.Unital g p m

theorem NativeParityBarMinimal33.toStored33 (h : NativeParityBarMinimal33 g p m) :
    FoldedMinimalRows33 g p m where
  unitDegree := h.unit.degree
  empty := h.noCurvature
  unary := h.minimal
  grade := fun w i hi => h.degree w i hi
  square := fun w => DFunLike.congr_fun h.codiff (word w)
  unitLeft := h.unit.left
  unitRight := h.unit.right
  higher := h.unit.higher
end Algebra

section Morphism
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {A : Type w}
abbrev NativeFoldedCochainRows33 (b : I→P k I) (e : Bool) (g : A→ℤ) :=
  (w : List A) → (HExt.model b e).c.X (foldDegree33 (foldedRowParity33 g w))

def readNativeFoldedRows33 (b : I→P k I) (e : Bool) (g : A→ℤ)
    (X : NativeFoldedCochainRows33 b e g) : Rows k I A :=
  fun w=>into b e (foldDegree33 (foldedRowParity33 g w)) (X w)

private theorem into_cast_eq33 (b : I→P k I) (e : Bool) {l r : ℤ} (h : l=r)
    (x : (HExt.model b e).c.X l) (y : (HExt.model b e).c.X r)
    (hxy : (h ▸ x)=y) : into b e l x=into b e r y := by
  cases h
  exact congrArg (into b e l) hxy

variable [DecidableEq I]

def nativeFoldedDRead33 (b : I→P k I) (e : Bool) (g : A→ℤ)
    (X : NativeFoldedCochainRows33 b e g) (w : List A) : Square.Flat k I :=
  into b e (foldDegree33 (!(foldedRowParity33 g w)))
    (actualFoldDiff33 (nativeActualPeriodicDG33 b e) (foldedRowParity33 g w) (X w))

def nativeFoldedPRead33 (b : I→P k I) (e : Bool) (g : A→ℤ)
    (X : NativeFoldedCochainRows33 b e g) (l r : List A) : Square.Flat k I :=
  into b e (foldDegree33 (foldParitySum33 (foldedRowParity33 g l) (foldedRowParity33 g r)))
    (actualFoldMul33 (nativeActualPeriodicDG33 b e) (foldedRowParity33 g l) (foldedRowParity33 g r)
      (X l) (X r))

structure NativeFoldedTaylorLaws33 (b : I→P k I) (e : Bool) (g : A→ℤ) (p : A)
    (m : Ops k A) (X : NativeFoldedCochainRows33 b e g) : Prop where
  noConstant : X []=0
  wordLaw : ∀ w,
    weigh (readNativeFoldedRows33 b e g X) (insertionBar g m (word w)) =
      nativeFoldedDRead33 b e g X w +
      ((splits w).map fun q : List A × List A =>
        koszulSign k (degree g q.1) • nativeFoldedPRead33 b e g X q.1 q.2).sum
  unit : ∃ h : foldDegree33 (foldedRowParity33 g [p])=0,
    (h ▸ X [p])=(HExt.model b e).u
  higher : ∀ w,p∈w → 2≤w.length → X w=0

theorem NativeFoldedTaylorLaws33.toStored33
    {b : I→P k I} {e : Bool} {g : A→ℤ} {p : A} {m : Ops k A}
    {X : NativeFoldedCochainRows33 b e g} (h : NativeFoldedTaylorLaws33 b e g p m X) :
    FoldedTaylorRows33 b e g p m (readNativeFoldedRows33 b e g X) := by
  refine ⟨?_,fun w=>into_grade b e _ (X w),?_,?_,?_⟩
  · change into b e _ (X [])=0
    rw [h.noConstant,map_zero]
  · intro w
    simpa only [nativeFoldedDRead33,nativeFoldedPRead33,into_foldedActualDiff33,
      into_foldedActualProduct33,foldedQuadratic33,readNativeFoldedRows33] using h.wordLaw w
  · obtain ⟨hz,hy⟩ := h.unit
    exact (into_cast_eq33 b e hz (X [p]) (HExt.model b e).u hy).trans (into_unit b e)
  · intro w hp hw
    change into b e _ (X w)=0
    rw [h.higher w hp hw,map_zero]
end Morphism

section Cohomology
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
  {J : Bool→Type} [∀ a,Fintype (J a)] {p : Sigma J}
  {b : I→P k I} {e : Bool} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}

/-- No new choice of cohomology map: the classes read out by the packet
are exactly the classes of the original, explicitly identified unary cycles. -/
theorem FoldedTaylorRows33.onClasses_eq_native33
    (t : FoldedTaylorRows33 b e (foldedSusp33 J) p m F)
    (hm : FoldedMinimalRows33 (foldedSusp33 J) p m)
    (c : ∀ a : Bool,J a → cycles (HExt.model b e).c (foldDegree33 a))
    (rows : ∀ (a : Bool) (j : J a),into b e (foldDegree33 a) (c a j).val = F [⟨a,j⟩])
    (a : Bool) : t.onClasses33 hm a = family (fun j=>cls (HExt.model b e).c (foldDegree33 a) (c a j)) := by
  apply congrArg (fun v : J a → H (HExt.model b e).c (foldDegree33 a) => family v)
  funext j
  have hc : (t.cycle_exists33 hm a j).choose = c a j :=
    Subtype.ext (into_inj b e (foldDegree33 a)
      ((t.cycle_exists33 hm a j).choose_spec.trans (rows a j).symm))
  exact congrArg (fun v : cycles (HExt.model b e).c (foldDegree33 a) =>
    cls (HExt.model b e).c (foldDegree33 a) v) hc
end Cohomology

section Span
variable {k : Type u} [Field k]
  {I : Type v} [Fintype I] [DecidableEq I]
  {B : Type v'} [Fintype B] [DecidableEq B]
  {J : Bool→Type} [∀ a,Fintype (J a)] {p : Sigma J}
  {b : I→P k I} {c : B→P k B} {e : Bool}

/-- A minimal parity field model in a homogeneous finite basis, equipped with
TWO actual, strict cochain-level A∞ maps and their genuine maps on cohomology.
This is the standard native external outcome (after a homogeneous basis choice),
not a descent packet and not the wanted isomorphism of equations. -/
structure NativeCommonStrictParitySpan33 (b : I→P k I) (c : B→P k B) (e : Bool)
    (J : Bool→Type) [∀ a,Fintype (J a)] (p : Sigma J) where
  op : Ops k (Sigma J)
  bar : NativeParityBarMinimal33 (foldedSusp33 J) p op
  left : NativeFoldedCochainRows33 b e (foldedSusp33 J)
  right : NativeFoldedCochainRows33 c e (foldedSusp33 J)
  leftLaw : NativeFoldedTaylorLaws33 b e (foldedSusp33 J) p op left
  rightLaw : NativeFoldedTaylorLaws33 c e (foldedSusp33 J) p op right
  lc : ∀ a : Bool,J a → cycles (HExt.model b e).c (foldDegree33 a)
  rc : ∀ a : Bool,J a → cycles (HExt.model c e).c (foldDegree33 a)
  lUnary : ∀ (a : Bool) (j : J a),into b e (foldDegree33 a) (lc a j).val =
    readNativeFoldedRows33 b e (foldedSusp33 J) left [⟨a,j⟩]
  rUnary : ∀ (a : Bool) (j : J a),into c e (foldDegree33 a) (rc a j).val =
    readNativeFoldedRows33 c e (foldedSusp33 J) right [⟨a,j⟩]
  lQuasi : ∀ a : Bool,Function.Bijective
    (family (fun j : J a=>cls (HExt.model b e).c (foldDegree33 a) (lc a j)) :
      (J a→k) →ₗ[k] H (HExt.model b e).c (foldDegree33 a))
  rQuasi : ∀ a : Bool,Function.Bijective
    (family (fun j : J a=>cls (HExt.model c e).c (foldDegree33 a) (rc a j)) :
      (J a→k) →ₗ[k] H (HExt.model c e).c (foldDegree33 a))

theorem NativeCommonStrictParitySpan33.toFoldedCommon33 (s : NativeCommonStrictParitySpan33 b c e J p) :
    FoldedCommon33 J p e b c := by
  let hm := s.bar.toStored33
  let t := s.leftLaw.toStored33
  let r := s.rightLaw.toStored33
  refine ⟨s.op,hm,readNativeFoldedRows33 b e (foldedSusp33 J) s.left,t,
    readNativeFoldedRows33 c e (foldedSusp33 J) s.right,r,?_,?_⟩
  · intro a
    rw [t.onClasses_eq_native33 hm s.lc s.lUnary a]
    exact s.lQuasi a
  · intro a
    rw [r.onClasses_eq_native33 hm s.rc s.rUnary a]
    exact s.rQuasi a
end Span

#print axioms NativeParityBarMinimal33.toStored33
#print axioms NativeFoldedTaylorLaws33.toStored33
#print axioms FoldedTaylorRows33.onClasses_eq_native33
#print axioms NativeCommonStrictParitySpan33.toFoldedCommon33
end HigherReconstruction.ContactDescent.Small
