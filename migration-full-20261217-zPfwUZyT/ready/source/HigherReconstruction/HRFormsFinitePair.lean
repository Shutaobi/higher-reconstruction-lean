import HigherReconstruction.HRFormsPair
import HigherReconstruction.HRFormsCompleted
import HigherReconstruction.OddRoofDRRecognition

/-! The same finite brackets as those used to read the interval equations,
with their shifted sign and with no change of windows or representatives. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 95000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {W n m : ℕ}

abbrev vRaw (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) : Tower k where
  G m := Weight.Trunc k I W d m
  down _ _ h := Weight.drop h

abbrev hRaw (P : Palette k I) (W : ℕ) (d : ℤ) : Tower k where
  G m := Trunc P .even (W:ℤ) d m
  down _ _ h := Submodule.factor (layer_mono P (j:=.even) (M:=(W:ℤ)) (p:=d) h)

variable (k) (o : Weight.Labels I)
variable (W) (p q : ℤ)

theorem poly_lower {i j : ℕ} (h : i ≤ j)
    (x : Weight.Trunc k I W (p+1) j) (y : Weight.Trunc k I W (q+1) j) :
    Weight.drop h ((Weight.χ k p • DR.Vectors.op o k W (p+1) (q+1) j) x y) =
      (Weight.χ k p • DR.Vectors.op o k W (p+1) (q+1) i)
        (Weight.drop h x) (Weight.drop h y) := by
  obtain ⟨u,rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=p+1) (m:=j) x
  obtain ⟨v,rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=q+1) (m:=j) y
  simp only [LinearMap.smul_apply,map_smul,DR.Vectors.op_at,Weight.Shell.cut_b,
    Weight.drop_window]

def polyPair : HRForms.Pair k where
  left := vectors k I W p
  right := vectors k I W q
  out := vRaw k I W ((p+1)+(q+1))
  raw j := Weight.χ k p • DR.Vectors.op o k W (p+1) (q+1) j
  lower h := poly_lower (k:=k) (o:=o) (W:=W) (p:=p) (q:=q) h

variable {k} (P : Palette k I)

def lowerH (P : Palette k I) (W : ℕ) (d : ℤ) {i j : ℕ} (h : i≤j) :=
  Submodule.factor (layer_mono P (j:=.even) (M:=(W:ℤ)) (p:=d) h)

theorem normalized_lower {i j : ℕ} (h : i ≤ j)
    (x : Trunc P .even (W:ℤ) (p+1) j) (y : Trunc P .even (W:ℤ) (q+1) j) :
    lowerH P W ((p+1)+(q+1)) h
      ((Weight.χ k p • IntervalQuotient.b P .even (W:ℤ) (p+1) (q+1) j) x y) =
      (Weight.χ k p • IntervalQuotient.b P .even (W:ℤ) (p+1) (q+1) i)
        (lowerH P W (p+1) h x) (lowerH P W (q+1) h y) := by
  obtain ⟨u,rfl⟩ := (layer P .even (W:ℤ) (p+1) j).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (layer P .even (W:ℤ) (q+1) j).mkQ_surjective y
  simp only [LinearMap.smul_apply,map_smul]
  rfl

def normalizedPair : HRForms.Pair k where
  left := arrays P W p
  right := arrays P W q
  out := hRaw P W ((p+1)+(q+1))
  raw j := Weight.χ k p • IntervalQuotient.b P .even (W:ℤ) (p+1) (q+1) j
  lower h := normalized_lower (P:=P) (W:=W) (p:=p) (q:=q) h

#print axioms poly_lower
#print axioms normalized_lower
#print axioms polyPair
#print axioms normalizedPair
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
