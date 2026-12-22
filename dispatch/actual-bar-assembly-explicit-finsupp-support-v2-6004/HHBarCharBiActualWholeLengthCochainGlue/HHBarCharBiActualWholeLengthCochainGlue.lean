import HigherReconstruction.HHBarCharBiLengthPrimitiveAssembly
import HigherReconstruction.HHBarCharBiModule
import HigherReconstruction.DiagonalBiactionModule
import HigherReconstruction.DiagonalEnrichedHom

/-! Adjacent agreement of genuine whole-bar cochains on the original
length stages gives a genuine whole-bar cochain with the same reads.
No bounded module or differential-commuting truncation is introduced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q)) (N : ModuleR (enveloped α hi).source)

theorem actualWholeBarCochain_glueLengths {p : ℤ}
    (H : ∀ n : ℕ, (maps (F.bi.asModule α hi) N).X p)
    (coherent : ∀ (n : ℕ) (q t : ℤ) (e : p+q=t) (x : (bar D).X q),
      x ∈ algebraicBarLength D n q →
        (H (n+1)).val () q t ⟨e⟩ x = (H n).val () q t ⟨e⟩ x) :
    ∃ h : (maps (F.bi.asModule α hi) N).X p,
      ∀ (n : ℕ) (q t : ℤ) (e : p+q=t) (x : (bar D).X q),
        x ∈ algebraicBarLength D n q →
          h.val () q t ⟨e⟩ x = (H n).val () q t ⟨e⟩ x := by
  let read (q t : ℤ) (e : p+q=t) (n : ℕ) :
      ↥(algebraicBarLength D n q) →ₗ[k] (N.c ()).X t :=
    ((H n).val () q t ⟨e⟩).comp (algebraicBarLength D n q).subtype
  have hc (q t : ℤ) (e : p+q=t) : ActualLengthMapCompatible D q (read q t e) := by
    intro n j hnj x
    change (H j).val () q t ⟨e⟩ x.val = (H n).val () q t ⟨e⟩ x.val
    obtain ⟨l,hl⟩ : ∃ l : ℕ, j=n+l := ⟨j-n,by omega⟩
    clear hnj
    subst j
    induction l with
    | zero => rfl
    | succ l ih =>
      have hx : x.val ∈ algebraicBarLength D (n+l) q :=
        algebraicBarLength_le D q (by omega) x.property
      exact (coherent (n+l) q t e x.val hx).trans ih
  let h : Family (F.bi.asModule α hi) N p := fun X q t e => by
    cases X
    exact assembleActualLengthMap D q (read q t e.down) (hc q t e.down)
  have hread (n : ℕ) (q t : ℤ) (e : p+q=t) (x : (bar D).X q)
      (hx : x ∈ algebraicBarLength D n q) :
      h () q t ⟨e⟩ x = (H n).val () q t ⟨e⟩ x :=
    assembleActualLengthMap_onStage D q (read q t e) (hc q t e) ⟨x,hx⟩
  have hbal : Respects h := by
    intro X Y q r s t m a b c e v x
    cases X
    cases Y
    let y : (bar D).X s := (F.bi.asModule α hi).act (X:=()) (Y:=()) q r s a v x
    obtain ⟨n,hn⟩ := algebraicBarLength_exhaustive_native D x
    obtain ⟨l,hl⟩ := algebraicBarLength_exhaustive_native D y
    let j := max n l
    have hx : x ∈ algebraicBarLength D j q :=
      algebraicBarLength_le D q (le_max_left n l) hn
    have hy : y ∈ algebraicBarLength D j s :=
      algebraicBarLength_le D s (le_max_right n l) hl
    have hj : Respects (H j).val := (H j).property
    change h () s m ⟨c⟩ y = N.act (X:=()) (Y:=()) t r m e v (h () q t ⟨b⟩ x)
    calc
      _ = (H j).val () s m ⟨c⟩ y := hread j s m c y hy
      _ = N.act (X:=()) (Y:=()) t r m e v ((H j).val () q t ⟨b⟩ x) :=
        @hj () () q r s t m a b c e v x
      _ = _ := congrArg (N.act (X:=()) (Y:=()) t r m e v) (hread j q t b x hx).symm
  exact ⟨⟨h,hbal⟩,hread⟩

#print axioms actualWholeBarCochain_glueLengths
end HigherReconstruction.Characteristic.DiagonalBar
