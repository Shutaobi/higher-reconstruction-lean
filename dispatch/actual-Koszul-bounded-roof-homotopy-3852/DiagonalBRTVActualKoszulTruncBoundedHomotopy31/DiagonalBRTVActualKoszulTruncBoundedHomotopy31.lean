import HigherReconstruction.DiagonalBRTVActualKoszulTruncBoundedFactor31

/-! The actual degree -1 homotopy of a bounded-above finite K-module
into a bounded K-module factors through the same lower good truncation.
The degree shift is used at the cutoff too, so all boundary representatives
give the same operator. The anti-K action and the full signed Hom
differential are preserved on the original quotient representatives.
This does not assume existence of a semi-free replacement or a roof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (X : NativeKoszulBoundedAbove31 F) {Y : KoszulBounded31 F}

abbrev NegativeToBounded31 :=
  (i : ℤ) → X.D.X i →ₗ[P k I] Y.base.cochain.X (target i (-1))

theorem factorNegative_killsIdeal31 (η : X.NegativeToBounded31 (Y:=Y))
    {a i : ℤ} (ha : a ≤ Y.base.lower) {x : X.D.X i} (hx : x ∈ nativeGoodTruncIdeal31 X.D a i) :
    η i x = 0 := by
  by_cases hi : i ≤ a
  · apply Y.base.outside_zero (target i (-1)) (.inl ?_)
    change i + (-1) < Y.base.lower
    omega
  · have hl : ¬i < a := by omega
    have he : i ≠ a := by omega
    rw [nativeGoodTruncIdeal31,if_neg hl,if_neg he,Submodule.mem_bot] at hx
    rw [hx,map_zero]

def factorNegative31 (η : X.NegativeToBounded31 (Y:=Y))
    {a : ℤ} (ha : a ≤ Y.base.lower) : Homogeneous (X.truncBase a) Y.base (-1) :=
  fun i => (nativeGoodTruncIdeal31 X.D a i).liftQ (η i)
    (fun _ hx => X.factorNegative_killsIdeal31 η ha hx)

theorem factorNegative_proj31 (η : X.NegativeToBounded31 (Y:=Y))
    {a : ℤ} (ha : a ≤ Y.base.lower) (i : ℤ) (x : X.D.X i) :
    X.factorNegative31 η ha i ((X.proj a).app i x) = η i x := rfl

theorem factorNegative_anti_h31 (η : X.NegativeToBounded31 (Y:=Y))
    (hη : ∀ i (x : X.D.X i), η (target i (-1)) (X.h i x) =
      -Y.action.h (target i (-1)) (η i x))
    {a : ℤ} (ha : a ≤ Y.base.lower) (i : ℤ) (z : (X.truncBase a).cochain.X i) :
    X.factorNegative31 η ha (target i (-1)) (X.truncH a i z) =
      -Y.action.h (target i (-1)) (X.factorNegative31 η ha i z) := by
  obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
  change X.factorNegative31 η ha (target i (-1)) (X.truncH a i ((X.proj a).app i x)) =
    -Y.action.h (target i (-1)) (X.factorNegative31 η ha i ((X.proj a).app i x))
  rw [X.truncH_proj,X.factorNegative_proj31,X.factorNegative_proj31]
  exact hη i x

def negativeDiff31 (η : X.NegativeToBounded31 (Y:=Y)) (i : ℤ) (x : X.D.X i) :
    Y.base.cochain.X (target i ((-1:ℤ)+1)) :=
  castComponent Y.base (postDegree i (-1)) (Y.base.cochain.d (target i (-1)) (η i x)) -
    degreeSign (P k I) (-1) • castComponent Y.base (preDegree i (-1)) (η (i+1) (X.D.d i x))

theorem factorNegative_delta31 (η : X.NegativeToBounded31 (Y:=Y))
    {a : ℤ} (ha : a ≤ Y.base.lower) (i : ℤ) (x : X.D.X i) :
    delta (-1) (X.factorNegative31 η ha) i ((X.proj a).app i x) = X.negativeDiff31 η i x := by
  have hd : (X.truncBase a).cochain.d i ((X.proj a).app i x) =
      (X.proj a).app (i+1) (X.D.d i x) := (X.proj a).comm i x
  simp only [delta_eval,hd,factorNegative_proj31,negativeDiff31]

theorem factorNegative_homotopy_eq31 (η : X.NegativeToBounded31 (Y:=Y))
    (f g : X.ToBounded (Y:=Y))
    (hη : ∀ i (x : X.D.X i), X.negativeDiff31 η i x =
      f.val.app i x - g.val.app i x)
    {a : ℤ} (ha : a ≤ Y.base.lower) (i : ℤ) (z : (X.truncBase a).cochain.X i) :
    delta (-1) (X.factorNegative31 η ha) i z =
      (X.factorChain31 f ha).app i z - (X.factorChain31 g ha).app i z := by
  obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.D a i z
  change delta (-1) (X.factorNegative31 η ha) i ((X.proj a).app i x) =
    (X.factorChain31 f ha).app i ((X.proj a).app i x) -
      (X.factorChain31 g ha).app i ((X.proj a).app i x)
  rw [factorNegative_delta31,factorChain_proj31,factorChain_proj31]
  exact hη i x

#print axioms factorNegative_killsIdeal31
#print axioms factorNegative_proj31
#print axioms factorNegative_anti_h31
#print axioms factorNegative_delta31
#print axioms factorNegative_homotopy_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.NativeKoszulBoundedAbove31
end
