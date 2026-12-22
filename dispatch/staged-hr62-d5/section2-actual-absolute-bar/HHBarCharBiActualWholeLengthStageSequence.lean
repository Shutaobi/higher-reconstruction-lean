import HigherReconstruction.HHBarCharBiActualWholeLengthCorrectionFromPrior

/-! Store the finite-stage corrections before any limit is taken. The
initial row has no word of length at most one. The sequence for the
original filtration is the successor shift of these stored rows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalTensor DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ j, Function.Injective (α.f.app j))
variable (N : ModuleR (enveloped α hi).source)

private theorem actualBar_zero_atMostOne (D : RawDG k g) {q : ℤ} (x : (bar D).X q)
    (hx : x.val ∈ upperWords k A 1) : x = 0 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  change x.val w = 0
  have hlong : x.val ∈ AtLeast k A 2 := x.property.1
  refine Finsupp.not_mem_support_iff.mp (fun hw => ?_)
  have h₁ : (FreeMonoid.toList w).length ≤ 1 := (Finsupp.mem_supported k _).mp hx hw
  have h₂ : 2 ≤ (FreeMonoid.toList w).length := (Finsupp.mem_supported k _).mp hlong hw
  omega

private theorem actualStage_successorBound (D : RawDG k g) (n : ℕ) (q : ℤ) (x : (bar D).X q) :
    (x.val ∈ upperWords k A ((n+1)+1)) = (x ∈ algebraicBarLength D n q) :=
  congrArg (fun j : ℕ => x.val ∈ upperWords k A j) (show (n+1)+1=n+2 by omega)

theorem actualWholeBarCochain_stageSequence (m : ℤ)
    (f : (maps (F.bi.asModule α hi) N).X (m+1))
    (closed : (maps (F.bi.asModule α hi) N).d (m+1) f=0)
    (acyclic : Acyclic (N.c ())) :
    ∃ G : ∀ n : ℕ, (maps (F.bi.asModule α hi) N).X m,
      (∀ (n : ℕ) (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q), x ∈ algebraicBarLength D n q →
        ((maps (F.bi.asModule α hi) N).d m (G n)).val () q t ⟨e⟩ x = f.val () q t ⟨e⟩ x) ∧
      (∀ (n : ℕ) (q t : ℤ) (e : m+q=t) (x : (bar D).X q), x ∈ algebraicBarLength D n q →
        (G (n+1)).val () q t ⟨e⟩ x = (G n).val () q t ⟨e⟩ x) := by
  let M := maps (F.bi.asModule α hi) N
  let Stage (n : ℕ) := {h : M.X m //
    ∀ (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q), x.val ∈ upperWords k A (n+1) →
      f.val () q t ⟨e⟩ x = (M.d m h).val () q t ⟨e⟩ x}
  let init : Stage 0 := ⟨0, by
    intro q t e x hx
    have hz : x=0 := actualBar_zero_atMostOne D x hx
    subst x
    simp only [map_zero]⟩
  let step (n : ℕ) (h : Stage n) :=
    actualWholeBarCochain_correctLength_fromPrior F α hi N n m f closed acyclic h.val h.property
  let next (n : ℕ) (h : Stage n) : Stage (n+1) :=
    ⟨(step n h).choose, fun q t e x hx =>
      ((step n h).choose_spec.2 q t e x (Eq.mp (actualStage_successorBound D n q x) hx)).symm⟩
  let H : ∀ n : ℕ, Stage n := fun n => Nat.rec init next n
  let G : ∀ n : ℕ, M.X m := fun n => (H (n+1)).val
  refine ⟨G,?_,?_⟩
  · intro n q t e x hx
    exact ((H (n+1)).property q t e x (Eq.mpr (actualStage_successorBound D n q x) hx)).symm
  · intro n q t e x hx
    exact (step (n+1) (H (n+1))).choose_spec.1 q t e x (Eq.mpr (actualStage_successorBound D n q x) hx)

#print axioms actualWholeBarCochain_stageSequence
end HigherReconstruction.Characteristic.DiagonalBar
