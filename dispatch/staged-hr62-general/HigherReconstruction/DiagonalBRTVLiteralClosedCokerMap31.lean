import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalBRTVEntryCok

/-! The ordinary map induced by a genuine closed literal parity matrix,
on the actual odd-to-even cokernels over the same original fibre. -/

noncomputable section
open scoped BigOperators
universe u v

namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q T : Label f}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- A true homogeneous literal matrix restricts to the appropriate
degree block of its source and target parity modules. -/
def literalBlock31 {n : ℤ} (x : ((literal φ f).dg.hom Q T).X n)
    (a b : ℤ) (e : (a+n)%2 = b%2) :
    Q.down.size.part B a →ₗ[B] T.down.size.part B b :=
  ((raw φ x).mulVecLin.domRestrict (Q.down.size.part B a)).codRestrict _ (by
    intro y i hi
    change ∑ j, raw φ x i j * y.val j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : 2*((a+Q.down.size.w j)/2) = a+Q.down.size.w j
    · have hM : raw φ x ∈ Q.down.size.entries T.down.size B n := x.property
      have hpar : (n+T.down.size.w i)%2 ≠ Q.down.size.w j%2 := by omega
      rw [((Shape.parity Q.down.size T.down.size B (raw φ x) n).mp hM) i j hpar,zero_mul]
    · rw [y.property j hj,mul_zero])

abbrev literalZeroBlock31 (x : ((literal φ f).dg.hom Q T).X 0) (a : ℤ) :
    Q.down.size.part B a →ₗ[B] T.down.size.part B a :=
  literalBlock31 φ x a a (by rw [add_zero])

theorem literalClosed_commutes31 (x : (literal φ f).dg.ZMap Q T 0) :
    T.down.D * raw φ x.val = raw φ x.val * Q.down.D := by
  have h : raw φ (((literal φ f).dg.hom Q T).d 0 x.val) = 0 :=
    congrArg (raw φ (q:=Q) (r:=T) (n:=0+1)) x.property
  rw [entry_d] at h
  change T.down.D * raw φ x.val - raw φ x.val * Q.down.D = 0 at h
  exact sub_eq_zero.mp h

theorem literalClosed_d₁31 (x : (literal φ f).dg.ZMap Q T 0)
    (y : Q.down.size.part B (-1)) :
    literalZeroBlock31 φ x.val 0 (Q.down.d₁ y) =
      T.down.d₁ (literalZeroBlock31 φ x.val (-1) y) := by
  apply Subtype.ext
  change (raw φ x.val).mulVec (Q.down.D.mulVec y.val) =
    T.down.D.mulVec ((raw φ x.val).mulVec y.val)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,literalClosed_commutes31 φ x]

def literalClosedToCoker31 (x : (literal φ f).dg.ZMap Q T 0) :
    Q.down.cok →ₗ[B] T.down.cok :=
  (LinearMap.range Q.down.d₁).mapQ (LinearMap.range T.down.d₁)
    (literalZeroBlock31 φ x.val 0) (by
      rintro _ ⟨y,rfl⟩
      exact ⟨literalZeroBlock31 φ x.val (-1) y,(literalClosed_d₁31 φ x y).symm⟩)

theorem literalClosedToCoker_mk31 (x : (literal φ f).dg.ZMap Q T 0)
    (y : Q.down.size.part B 0) :
    literalClosedToCoker31 φ x ((LinearMap.range Q.down.d₁).mkQ y) =
      (LinearMap.range T.down.d₁).mkQ (literalZeroBlock31 φ x.val 0 y) := rfl

#print axioms literalBlock31
#print axioms literalClosed_commutes31
#print axioms literalClosed_d₁31
#print axioms literalClosedToCoker31
#print axioms literalClosedToCoker_mk31
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}

/-- The actual R-linear map, via the original π, whose H⁰ naturality
is needed for an arrow-level Orlov normalization. -/
def onLiteralClosedCoker31
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M :=
  s.descendMap Q.down.killed T.down.killed
    (Z2.literalClosedToCoker31 (algebraMap k (P k I)) x)

theorem onLiteralClosedCoker_mk31
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
    (y : Q.down.size.part (P k I) 0) :
    onLiteralClosedCoker31 s x ((LinearMap.range Q.down.d₁).mkQ y) =
      (LinearMap.range T.down.d₁).mkQ
        (Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 y) := rfl

#print axioms onLiteralClosedCoker31
#print axioms onLiteralClosedCoker_mk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
