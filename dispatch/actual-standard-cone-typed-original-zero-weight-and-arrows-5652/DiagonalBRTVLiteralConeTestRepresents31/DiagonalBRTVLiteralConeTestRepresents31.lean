import HigherReconstruction.DiagonalBRTVLiteralConeTestArrows31
import HigherReconstruction.DiagonalBRTVAdmit

/-! Exact native representability of the literal standard cone:
the original Test.check is literally row grafting in every degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalTriangle DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeCheckTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeCheckTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "T₀" => (ULift.up T : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

open scoped Classical in
theorem literalConeTest_check_rows31 (U : Label f) (n : ℤ)
    (p : (mappingCone (Table.post U (literalConeTest31 φ Q T h hg).f)).X n) :
    ((literalConeTest31 φ Q T h hg).check U).app n p =
      literalConeRowJoin31 φ Q T h hg U n p.1 p.2 := by
  apply Subtype.ext
  let e : -1+(n+1)=n := by omega
  change raw φ ((L₀).m (zero_add n) (literalConeInclusion31 φ Q T h hg).val p.1) +
    raw φ ((L₀).m e (literalConeNull31 φ Q T h hg) p.2) =
      literalConeRawRowJoin31 (raw φ p.1) (raw φ p.2)
  rw [entry_mul,entry_mul]
  change literalConeRawRowJoin31 (1 : Matrix T.size.idx T.size.idx A) 0 * raw φ p.1 +
    literalConeRawRowJoin31 0 (1 : Matrix Q.size.idx Q.size.idx A)*raw φ p.2 =
      literalConeRawRowJoin31 (raw φ p.1) (raw φ p.2)
  rw [literalConeRawRowJoin_mul31,literalConeRawRowJoin_mul31,Matrix.one_mul,Matrix.zero_mul,
    Matrix.zero_mul,Matrix.one_mul,← literalConeRawRowJoin_add31,add_zero,zero_add]

theorem literalConeTest_represents31 : (literalConeTest31 φ Q T h hg).represents := by
  intro U
  apply ConeTransport.strictIso
  intro n
  have e : ⇑(((literalConeTest31 φ Q T h hg).check U).app n) =
      (fun p : ((L₀).hom U (T₀)).X n × ((L₀).hom U (Q₀)).X (n+1) =>
        literalConeRowJoin31 φ Q T h hg U n p.1 p.2) :=
    funext (literalConeTest_check_rows31 φ Q T h hg U n)
  rw [e]
  exact literalConeRowJoin_bij31 φ Q T h hg U n

#print axioms literalConeTest_check_rows31
#print axioms literalConeTest_represents31
end HigherReconstruction.PointRecovery.Morita.Z2
end
