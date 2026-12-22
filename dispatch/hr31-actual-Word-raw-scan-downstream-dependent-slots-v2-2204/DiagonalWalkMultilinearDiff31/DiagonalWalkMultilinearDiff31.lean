import HigherReconstruction.DiagonalWalkRawOutputFrontMultilinear31
import HigherReconstruction.DiagonalWalkRawScanVarySuffix31

/-! The genuine raw signed operator restricts to the full product of
multilinear Hochschild cochains on each native Table. The old Walk.Closed
predicate is its degreewise kernel. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r n : ℤ} {x y : S}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000

theorem rawDiff31_splitAt (f : RawTerms31 L r) (a : Walk L x y) (h : a.deg+(r+1)=n) :
    rawCoeff31 (rawDiff31 L r f) a h = outputDTerms31 (rawCoeff31 f) a h -
      (frontTerms31 (rawCoeff31 f) a h + scanTerms31 (rawCoeff31 f) a h) := by
  rw [rawDiff31_at, rawDiffAt31_apply]
  unfold outputDTerms31 frontTerms31 scanTerms31 rhs
  rw [rawDiffTransportLM31_apply]

theorem rawDiff31_multilinear (f : RawTerms31 L r) (hf : Multilinear (rawCoeff31 f)) :
    Multilinear (rawCoeff31 (rawDiff31 L r f)) := by
  intro x y z d p n v u h
  obtain ⟨D,hD⟩ := outputDTerms31_multilinear hf (p:=p) (n:=n) v u h
  obtain ⟨F,hF⟩ := frontTerms31_multilinear hf (p:=p) (n:=n) v u h
  obtain ⟨T,hT⟩ := scanTerms31_multilinear hf (p:=p) (n:=n) v u h
  refine ⟨D-(F+T), fun a => ?_⟩
  have e : (v.append (.cons a u)).deg+(r+1)=n := by rw [deg_append,deg_cons]; exact h
  change rawCoeff31 (rawDiff31 L r f) (v.append (.cons a u)) e = D a - (F a + T a)
  rw [rawDiff31_splitAt]
  exact congrArg₂ (·-·) (hD a) (congrArg₂ (·+·) (hF a) (hT a))

def multilinearDiff31 (L : Table.{u,v,w} k S) (r : ℤ) :
    multilinearTerms31 L r →ₗ[k] multilinearTerms31 L (r+1) where
  toFun f := ⟨rawDiff31 L r f.val, rawDiff31_multilinear f.val f.property⟩
  map_add' f g := Subtype.ext (map_add (rawDiff31 L r) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (rawDiff31 L r) c f.val)

theorem multilinearDiff31_val (f : multilinearTerms31 L r) :
    (multilinearDiff31 L r f).val = rawDiff31 L r f.val := rfl

theorem multilinearDiff31_eq_zero_iff (f : multilinearTerms31 L r) :
    multilinearDiff31 L r f = 0 ↔ Closed (rawCoeff31 f.val) := by
  constructor
  · intro h
    exact (rawDiff31_eq_zero_iff f.val).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (rawDiff31_eq_zero_iff f.val).mpr h

#print axioms rawDiff31_splitAt
#print axioms rawDiff31_multilinear
#print axioms multilinearDiff31
#print axioms multilinearDiff31_val
#print axioms multilinearDiff31_eq_zero_iff
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
