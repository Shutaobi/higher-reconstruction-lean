import HigherReconstruction.DiagonalBRTVAffineFiniteMFContractibleRealization31
import HigherReconstruction.DiagonalBRTVAffineFiniteMFTotalizer31

/-! Totalizations of all exact triples in the actual affine finite
projective model contribute genuine zero objects in the original
literal homotopy category. This is the generator assertion used
when comparing H⁰(MF) to EP's absolute quotient, not a claim of
a new dg/singularity comparison in isolation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
open FormalDiagonalHessian DiagonalEnriched
open DiagonalClasses (cls cls_eq)
universe u v
variable {k : Type u} [Field k] {S : Type (v+1)}

theorem epLiteralIdentityBoundary_HZero31 (L : Table.{u,v,v+1} k S) {Q : S}
    (H : (L.hom Q Q).X (-1))
    (h : (show (L.hom Q Q).X 0 from (L.hom Q Q).d (-1) H) = L.id Q) :
    L.ident Q = 0 := by
  rw [Table.ident,← map_zero (cls (L.hom Q Q) 0)]
  apply (cls_eq _ _).mpr
  change L.id Q - 0 ∈ boundaries (L.hom Q Q) 0
  rw [sub_zero]
  have hH := (boundary_at (D:=L.hom Q Q) (n:=(-1:ℤ))
    ((L.hom Q Q).d (-1) H)).mpr ⟨H,rfl⟩
  change (show (L.hom Q Q).X 0 from (L.hom Q Q).d (-1) H) ∈ boundaries (L.hom Q Q) 0 at hH
  rwa [h] at hH

variable {B : Type v} [CommRing B] {f : B}
theorem epLiteralFiniteContract_identZero31 {φ : k →+* B} {T : FiniteMF B f}
    (U : epLiteralFiniteContract31 φ T) :
    (literal φ f).dg.ident (ULift.up U.matrix) = 0 :=
  epLiteralIdentityBoundary_HZero31 (literal φ f).dg U.oddHomotopy U.identity

private theorem epRowExactCompZero31 {R : Type v} [CommRing R] {A B C : Type v}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C) (h : LinearMap.range i = LinearMap.ker p) :
    p.comp i = 0 := by
  apply LinearMap.ext
  intro x
  change i x ∈ LinearMap.ker p
  rw [← h]
  exact ⟨x,rfl⟩

variable {I : Type u} [Fintype I] {F : P k I}
set_option maxRecDepth 4300

theorem epActualAffineAbsoluteGenerator_zero31
    (A B C : FiniteMF (P k I) F)
    (i₀ : A.E →ₗ[P k I] B.E) (i₁ : A.O →ₗ[P k I] B.O)
    (p₀ : B.E →ₗ[P k I] C.E) (p₁ : B.O →ₗ[P k I] C.O)
    (hi₀ : Function.Injective i₀) (hi₁ : Function.Injective i₁)
    (hp₀ : Function.Surjective p₀) (hp₁ : Function.Surjective p₁)
    (he₀ : LinearMap.range i₀ = LinearMap.ker p₀) (he₁ : LinearMap.range i₁ = LinearMap.ker p₁)
    (hI₀ : B.d₀.comp i₀ = i₁.comp A.d₀) (hI₁ : B.d₁.comp i₁ = i₀.comp A.d₁)
    (hP₀ : C.d₀.comp p₀ = p₁.comp B.d₀) (hP₁ : C.d₁.comp p₁ = p₀.comp B.d₁) :
    let T := epFiniteMFExactTotal31 A B C i₀ i₁ p₀ p₁ (epRowExactCompZero31 i₀ p₀ he₀)
      (epRowExactCompZero31 i₁ p₁ he₁) hI₀ hI₁ hP₀ hP₁
    ∃ U : epLiteralFiniteContract31 (algebraMap k (P k I)) T,
      (literal (algebraMap k (P k I)) F).dg.ident (ULift.up U.matrix) = 0 := by
  intro T
  have hT := epFiniteMFExactTotal_contracts31 A B C i₀ i₁ p₀ p₁
    (epRowExactCompZero31 i₀ p₀ he₀) (epRowExactCompZero31 i₁ p₁ he₁)
    hI₀ hI₁ hP₀ hP₁ hi₀ hi₁ hp₀ hp₁ he₀ he₁
  obtain ⟨U⟩ := epFiniteMFContractible_realized31 T hT
  exact ⟨U,epLiteralFiniteContract_identZero31 U⟩

#print axioms epLiteralIdentityBoundary_HZero31
#print axioms epLiteralFiniteContract_identZero31
#print axioms epActualAffineAbsoluteGenerator_zero31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
