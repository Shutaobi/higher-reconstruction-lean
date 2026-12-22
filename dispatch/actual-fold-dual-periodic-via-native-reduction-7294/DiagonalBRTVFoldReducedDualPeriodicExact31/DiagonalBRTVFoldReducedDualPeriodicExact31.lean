import HigherReconstruction.DiagonalBRTVFoldReducedCovectorLift31
import HigherReconstruction.DiagonalBRTVFoldReducedPeriodicExact31

/-! Dual exactness of the very same reduced Fold d₀,d₁, by dividing the
ambient covector composite by F and cancelling F in its scalar target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F))

private theorem foldReducedDualFactor31 {i j : ℤ} (hF : F ≠ 0)
    (L : U.obj.part i →ₗ[P k I] U.obj.part j) (K : U.obj.part j →ₗ[P k I] U.obj.part i)
    (hLK : ∀ z, L (K z) = F • z)
    (φ : (Fold.Row U j → R) →ₗ[R] R)
    (hφ : ∀ y, φ (foldPartReducedMap31 s U L y) = 0) :
    ∃ ψ : (Fold.Row U i → R) →ₗ[R] R, ∀ x, ψ (foldPartReducedMap31 s U K x) = φ x := by
  obtain ⟨b,hb⟩ := foldReducedCovector_liftAmbient31 s U j φ
  let mF : P k I →ₗ[P k I] P k I := F • LinearMap.id
  have hM : Function.Injective mF := by
    intro x y e
    exact mul_left_cancel₀ hF (show F*x = F*y from e)
  have hr (x : U.obj.part i) : (b.comp L) x ∈ Set.range mF := by
    have hπ : s.π (b (L x)) = 0 := by
      rw [hb, ← foldPartReducedMap31_read s U L x, hφ]
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp ((s.eq_zero (b (L x))).mp hπ)
    exact ⟨c,hc.symm⟩
  let a := (b.comp L).codLift mF hM hr
  have ha (x : U.obj.part i) : F * a x = b (L x) :=
    congrArg (fun t : U.obj.part i →ₗ[P k I] P k I => t x)
      (LinearMap.comp_codLift (b.comp L) mF hM hr)
  have hAK (x : U.obj.part j) : a (K x) = b x := by
    apply mul_left_cancel₀ hF
    calc
      _ = b (L (K x)) := ha (K x)
      _ = _ := by rw [hLK, map_smul, smul_eq_mul]
  refine ⟨foldReducedCovector31 s U i a,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := foldPartReduce31_onto s U j x
  rw [foldPartReducedMap31_read,foldReducedCovector_read31,hAK,hb]

theorem foldReducedEvenDualExact31 (hF : F ≠ 0) (φ : (Fold.Row U 0 → R) →ₗ[R] R)
    (hφ : ∀ y, φ (foldReducedDOne31 s U y) = 0) :
    ∃ ψ : (Fold.Row U (-1) → R) →ₗ[R] R, ∀ x, ψ (foldReducedDZero31 s U x) = φ x :=
  foldReducedDualFactor31 s U hF (Fold.d₁ U) (Fold.d₀ U) (Fold.square U) φ hφ

theorem foldReducedOddDualExact31 (hF : F ≠ 0) (φ : (Fold.Row U (-1) → R) →ₗ[R] R)
    (hφ : ∀ y, φ (foldReducedDZero31 s U y) = 0) :
    ∃ ψ : (Fold.Row U 0 → R) →ₗ[R] R, ∀ x, ψ (foldReducedDOne31 s U x) = φ x :=
  foldReducedDualFactor31 s U hF (Fold.d₀ U) (Fold.d₁ U) (Fold.square' U) φ hφ

#print axioms foldReducedEvenDualExact31
#print axioms foldReducedOddDualExact31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
