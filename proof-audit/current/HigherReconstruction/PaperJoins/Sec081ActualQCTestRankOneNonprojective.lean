import HigherReconstruction.PaperJoins.Sec081OriginalCentralGammaFromIndependentMarkedEnd
import HigherReconstruction.D5GeoGenerator
import HigherReconstruction.FAClosed
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! A finite projective actual section module makes the literal rank-one
structural projector full. The contradiction requires detection only at
the specified nonzero acyclic object, not a generator of every object of
the ambient derived category. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
universe u v
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
variable {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
variable {Y : Scheme.{u}} {V : Y.Modules}
variable (a : R→+*chartRing (⊤ : Y.Opens))
variable (j : nativeStructureModule Y ⟶ V) (p : V ⟶ nativeStructureModule Y)
variable (l : N→ₗ[R] R) (v : N) (lv : l v=1)
variable (φ : letI := nativeActualGlobalEndBaseAlgebra a V; CategoryTheory.End V ≃ₐ[R] Module.End R N)
variable (mark : φ (CategoryTheory.End.of (p ≫ j))=originalMarkedRankOneOp81 l v)

include a l v lv φ mark in
private theorem originalSameRankOneProjectorFullIfProjectiveActualQCTest81 [Module.Projective R N] :
    ∃ n : ℕ, ∃ (A B : Fin n→CategoryTheory.End V),
      (∑ i, A i*(CategoryTheory.End.of (p≫j))*B i)=1 := by
  letI := nativeActualGlobalEndBaseAlgebra a V
  obtain ⟨n,f,g,_,_,split⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  let w (i : Fin n) := f (Pi.single i 1)
  let ell (i : Fin n) : N→ₗ[R] R := (LinearMap.proj i).comp g
  let F (i : Fin n) := originalMarkedRankOneOp81 l (w i)
  let G (i : Fin n) := originalMarkedRankOneOp81 (ell i) v
  let P := originalMarkedRankOneOp81 l v
  have FG (i : Fin n) (x : N) : (F i * P * G i) x = ell i x • w i := by
    change l (l (ell i x • v) • v) • w i = ell i x • w i
    rw [l.map_smul,lv,smul_eq_mul,mul_one,l.map_smul,lv,smul_eq_mul,mul_one]
  have frame (x : N) : ∑ i, ell i x • w i=x := calc
    _ = f (∑ i, Pi.single i (g x i)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show ell i x=g x i from rfl]
      change g x i • f (Pi.single i 1)=_
      rw [←map_smul]
      apply congrArg f
      funext k
      simp only [Pi.smul_apply,Pi.single_apply,smul_eq_mul]
      split <;> simp
    _ = x := by rw [Finset.univ_sum_single]; exact LinearMap.congr_fun split _
  have total : ∑ i, F i*P*G i = 1 := by
    apply LinearMap.ext
    intro x
    change (∑ i, F i*P*G i) x=x
    simpa only [LinearMap.sum_apply,FG] using frame x
  refine ⟨n,fun i => φ.symm (F i),fun i => φ.symm (G i),?_⟩
  apply φ.injective
  simp only [map_sum,map_mul,φ.apply_symm_apply,mark,map_one]
  exact total

/- Apply to the actual same central tilting object and the push-forward
of the line from its actual closed exceptional curve. The only
geometric test-object inputs here are its nonzero identity and the
computed (by its chart complex) O-Homs. The rank-one fullness and
loss of generation are deductions for the literal split O-projector. -/
include a j p l v lv φ mark in
theorem originalCentralDetectedTestForceNonprojectiveActualQCTest81
    {D : Type v} [Category D] [Preadditive D]
    (embed : Y.Modules ⥤ D) [Functor.Additive embed]
    (S : ℤ→D⥤D) (Z : D)
    (detectZ : (∀ n : ℤ, Subsingleton (embed.obj V ⟶ (S n).obj Z)) → IsZero Z)
    (acyclic : ∀ n : ℤ, Subsingleton (embed.obj (nativeStructureModule Y) ⟶ (S n).obj Z))
    (nonzero : ¬ IsZero Z) : ¬ Module.Projective R N := by
  intro h
  letI := h
  obtain ⟨n,A,B,total⟩ := originalSameRankOneProjectorFullIfProjectiveActualQCTest81 a j p l v lv φ mark
  have catTotal : (∑ i, (B i).asHom ≫ p ≫ j ≫ (A i).asHom) = 𝟙 V := by
    change (∑ i, (B i).asHom ≫ ((p≫j)≫(A i).asHom)) = 𝟙 V at total
    simpa only [Category.assoc] using total
  have detectZero (k : ℤ) : Subsingleton (embed.obj V ⟶ (S k).obj Z) := by
    letI := acyclic k
    have kill (f : embed.obj V ⟶ (S k).obj Z) : f=0 := calc
      f = (𝟙 (embed.obj V)) ≫ f := (Category.id_comp f).symm
      _ = (∑ i, embed.map ((B i).asHom ≫ p ≫ j ≫ (A i).asHom)) ≫ f := by
        rw [←embed.map_sum,catTotal,embed.map_id]
      _ = 0 := by
        rw [Preadditive.sum_comp]
        apply Finset.sum_eq_zero
        intro i _
        have vanish : embed.map j ≫ embed.map (A i).asHom ≫ f=0 := Subsingleton.elim _ _
        simp only [embed.map_comp,Category.assoc,vanish,Limits.comp_zero]
    exact ⟨fun f g => (kill f).trans (kill g).symm⟩
  exact nonzero (detectZ detectZero)

#print axioms originalCentralDetectedTestForceNonprojectiveActualQCTest81
end HigherReconstruction.D5ActualAffine
end
