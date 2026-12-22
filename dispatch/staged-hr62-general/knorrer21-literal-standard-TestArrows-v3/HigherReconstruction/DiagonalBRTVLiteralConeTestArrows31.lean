import HigherReconstruction.DiagonalBRTVLiteralConeTableRows31
import HigherReconstruction.DiagonalBRTVTest

/-! The original closed map and the literal inclusion/null homotopy
of its actual standard matrix cone. The degree −1 lower identity
satisfies the exact original d h = i f. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalTriangle DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeArrowsTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeArrowsTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "T₀" => (ULift.up T : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeInput31 : (L₀).ZMap (Q₀) (T₀) 0 := by
  let x : ((L₀).hom (Q₀) (T₀)).X 0 := ⟨g,h⟩
  refine ⟨x,?_⟩
  apply Subtype.ext
  change raw φ (((L₀).hom (Q₀) (T₀)).d 0 x)=0
  rw [entry_d]
  change T.D*g-twist 0 (g*Q.D)=0
  simp [twist,hg]

open scoped Classical in
def literalConeInclusionValue31 : ((L₀).hom (T₀) (C₀)).X 0 := by
  refine ⟨literalConeRawRowJoin31 (1 : Matrix T.size.idx T.size.idx A) 0,?_⟩
  apply (T.size.parity (Factor.literalConeShape31 Q T) A _ 0).mpr
  rintro (a|a) b hb
  · have e : a≠b := by
      intro e
      subst a
      apply hb
      change (0+T.size.w b)%2 = T.size.w b%2
      rw [zero_add]
    change (1 : Matrix T.size.idx T.size.idx A) a b=0
    simp [e]
  · rfl

open scoped Classical in
def literalConeInclusion31 : (L₀).ZMap (T₀) (C₀) 0 := by
  refine ⟨literalConeInclusionValue31 φ Q T h hg,?_⟩
  apply Subtype.ext
  change raw φ (((L₀).hom (T₀) (C₀)).d 0 (literalConeInclusionValue31 φ Q T h hg))=0
  rw [entry_d]
  suffices hz : (Matrix.fromBlocks T.D g 0 (-Q.D) * literalConeRawRowJoin31 (1 : Matrix T.size.idx T.size.idx A) 0 : Matrix (T.size.idx ⊕ Q.size.idx) T.size.idx A) -
    twist 0 (literalConeRawRowJoin31 (1 : Matrix T.size.idx T.size.idx A) 0*T.D)=0 from hz
  rw [literalConeRawRowJoin_oneMul31,literalConeRawRowJoin_mul31]
  simp [twist]

open scoped Classical in
def literalConeNull31 : ((L₀).hom (Q₀) (C₀)).X (-1) := by
  refine ⟨literalConeRawRowJoin31 0 (1 : Matrix Q.size.idx Q.size.idx A),?_⟩
  apply (Q.size.parity (Factor.literalConeShape31 Q T) A _ (-1)).mpr
  rintro (a|a) b hb
  · rfl
  · have e : a≠b := by
      intro e
      subst a
      change (-1+(Q.size.w b+1))%2 ≠ Q.size.w b%2 at hb
      omega
    change (1 : Matrix Q.size.idx Q.size.idx A) a b=0
    simp [e]

open scoped Classical in
theorem literalConeNull_d31 :
    ((L₀).hom (Q₀) (C₀)).d (-1) (literalConeNull31 φ Q T h hg) =
      (L₀).m (zero_add 0) (literalConeInclusion31 φ Q T h hg).val (literalConeInput31 φ Q T h hg).val := by
  apply Subtype.ext
  change raw φ (((L₀).hom (Q₀) (C₀)).d (-1) (literalConeNull31 φ Q T h hg)) =
    raw φ ((L₀).m (zero_add 0) (literalConeInclusion31 φ Q T h hg).val (literalConeInput31 φ Q T h hg).val)
  rw [entry_d,entry_mul]
  suffices hz : (Matrix.fromBlocks T.D g 0 (-Q.D) * literalConeRawRowJoin31 0 (1 : Matrix Q.size.idx Q.size.idx A) : Matrix (T.size.idx ⊕ Q.size.idx) Q.size.idx A) -
    twist (-1) (literalConeRawRowJoin31 0 (1 : Matrix Q.size.idx Q.size.idx A)*Q.D) =
      literalConeRawRowJoin31 (1 : Matrix T.size.idx T.size.idx A) 0*g from hz
  rw [literalConeRawRowJoin_oneMul31,literalConeRawRowJoin_mul31,literalConeRawRowJoin_mul31]
  simp only [Matrix.mul_zero,Matrix.mul_one,Matrix.zero_mul,Matrix.one_mul,zero_add,
    show ∀ x : Matrix (T.size.idx⊕Q.size.idx) Q.size.idx A, twist (-1) x = -x by intro x; simp [twist],
    sub_neg_eq_add]
  rw [← literalConeRawRowJoin_add31,add_zero,neg_add_cancel]

def literalConeTest31 : (L₀).Test (Q₀) (T₀) (C₀) :=
  ⟨literalConeInput31 φ Q T h hg,literalConeInclusion31 φ Q T h hg,
    literalConeNull31 φ Q T h hg,literalConeNull_d31 φ Q T h hg⟩

#print axioms literalConeInput31
#print axioms literalConeInclusion31
#print axioms literalConeNull_d31
#print axioms literalConeTest31
end HigherReconstruction.PointRecovery.Morita.Z2
end
