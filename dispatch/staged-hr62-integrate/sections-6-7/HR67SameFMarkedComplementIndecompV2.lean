import HigherReconstruction.HR67SameFMarkedCornerReinsertAlgebra
import HigherReconstruction.HR67SameFMarkedComplementGlobalNontrivial
import HigherReconstruction.HR67SameFMarkedComplementEndLift
import HigherReconstruction.PeifferNodeBasic

/-! Transfer the idempotent criterion to the actual global sections of
the same marked sheaf summand. The hypotheses on that sheaf and on the
natural original End map are explicit, and are not produced here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedComplementIndecomp_ofSheafIdempotents
    (hS : (𝟙 S.summand) ≠ (0 : S.summand ⟶ S.summand))
    (hIdem : ∀ g : End S.summand, g * g = g → g = 0 ∨ g = 1) :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    Function.Bijective (nativeSameFMarkedGlobalEndPush f topIso j p split S) →
      HigherReconstruction.ResidueDual.Node.Indecomp R (NativeActualGlobalSections S.summand) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeActualGlobalSections S.summand
  letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let i := nativeSameFMarkedCornerVertex j p (some ())
  change Function.Bijective τ → HigherReconstruction.ResidueDual.Node.Indecomp R M
  intro hτ
  letI : Nontrivial M := nativeSameFMarkedComplementGlobalNontrivial f topIso j p split S hS hτ.1
  apply HigherReconstruction.ResidueDual.Node.indecomp_of_idem
  intro v hv
  let b : Module.End R (R × M) := (LinearMap.inr R R M).comp (v.comp (LinearMap.snd R R M))
  have hb : b * b = b := by
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change ((0 : R), v (v m)) = (0, v m)
    exact Prod.ext rfl (LinearMap.congr_fun hv m)
  obtain ⟨g, hg, uniq⟩ := nativeSameFMarkedComplementEndLift f topIso j p split S hτ v
  let z : End S.summand := End.of g
  have hz : τ (S.cornerReinsert S z) = b := hg
  have hz₂ : τ (S.cornerReinsert S (z * z)) = b := by
    rw [S.cornerReinsert_self_mul, map_mul, hz, hb]
  have idZ : z * z = z := uniq (z * z) hz₂
  rcases hIdem z idZ with h₀ | h₁
  · have hB : (0 : Module.End R (R × M)) = b := by
      calc
        _ = τ (S.cornerReinsert S 0) := by rw [S.cornerReinsert_self_zero, map_zero]
        _ = τ (S.cornerReinsert S z) :=
          congrArg (fun q : End S.summand => τ (S.cornerReinsert S q)) h₀.symm
        _ = _ := hz
    left
    apply LinearMap.ext
    intro m
    exact (congrArg (fun q : Module.End R (R × M) => (q (0, m)).2) hB).symm
  · have hB : τ i = b := by
      calc
        _ = τ (S.cornerReinsert S (1 : End S.summand)) :=
          congrArg τ (S.cornerReinsert_self_one).symm
        _ = τ (S.cornerReinsert S z) :=
          congrArg (fun q : End S.summand => τ (S.cornerReinsert S q)) h₁.symm
        _ = _ := hz
    right
    apply LinearMap.ext
    intro m
    have hi : τ i (0, m) = (0, m) :=
      nativeSameFMarkedGlobalEndPush_complement f topIso j p split S 0 m
    have hr := congrArg (fun q : Module.End R (R × M) => (q (0, m)).2) hB
    change (τ i (0, m)).2 = v m at hr
    exact hr.symm.trans (congrArg (fun q : R × M => q.2) hi)

#print axioms nativeSameFMarkedComplementIndecomp_ofSheafIdempotents
end HigherReconstruction.D5ActualAffine
end
