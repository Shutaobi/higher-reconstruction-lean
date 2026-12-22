import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOntoCover31
import HigherReconstruction.DiagonalBRTVActualKoszulStrictPullback31

/-! Resolve both endpoints of a genuine strict bounded K-arrow on an
actual commuting square. The sources are finite projective, and both
vertical arrows are quasi-isomorphisms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

structure NativeKoszulProjectiveArrowLift31 {A B : KoszulBounded31 F} (f : A ⟶ B) where
  left : actualKoszulFiniteProjectiveObj31 F
  right : actualKoszulFiniteProjectiveObj31 F
  arrow : left.val ⟶ right.val
  p : left.val ⟶ A
  q : right.val ⟶ B
  quasiP : quasi31 F p
  quasiQ : quasi31 F q
  square : arrow ≫ q = p ≫ f

variable [Fintype I]

theorem nativeKoszulProjectiveArrowLift_actual31 (a : Affine F)
    {A B : KoszulBounded31 F} (f : A ⟶ B) : Nonempty (NativeKoszulProjectiveArrowLift31 f) := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨B',q,hq,honto⟩ := actualKoszulCohsProjectiveOntoCover31 a B
  let K := nativeKoszulStrictPullback31 f q
  let p₀ := nativeKoszulStrictPullback_left31 f q
  let q₀ := nativeKoszulStrictPullback_right31 f q
  obtain ⟨A',s,hs,_⟩ := actualKoszulCohsProjectiveOntoCover31 a K
  have hp₀ : quasi31 F p₀ := nativeKoszulStrictPullback_quasi31 f q honto hq
  have hp : quasi31 F (s ≫ p₀) := DiagonalTower.Quasi.comp hs hp₀
  have he : (s ≫ q₀) ≫ q = (s ≫ p₀) ≫ f := by
    rw [Category.assoc,Category.assoc]
    exact congrArg (fun c : K ⟶ B => s ≫ c) (nativeKoszulStrictPullback_comm31 f q).symm
  exact ⟨⟨A',B',s ≫ q₀,s ≫ p₀,q,hp,hq,he⟩⟩

#print axioms nativeKoszulProjectiveArrowLift_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
