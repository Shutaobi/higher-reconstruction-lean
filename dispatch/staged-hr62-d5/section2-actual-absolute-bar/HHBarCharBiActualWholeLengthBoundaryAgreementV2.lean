import HigherReconstruction.HHBarCharBiLengthFiltration
import HigherReconstruction.HHBarCharBiModule
import HigherReconstruction.DiagonalBiactionModule
import HigherReconstruction.DiagonalEnrichedHom

/-! Agreement across one original length step also holds for the
boundaries on the earlier stage. This uses the actual filtered bar
differential, not a splitting or a constructed all-length cochain. -/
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

theorem actualWholeBarCochain_boundary_agreesOnLength (n : ℕ) (m : ℤ)
    (h h' : (maps (F.bi.asModule α hi) N).X m)
    (agree : ∀ (q t : ℤ) (e : m+q=t) (x : (bar D).X q), x ∈ algebraicBarLength D n q →
      h'.val () q t ⟨e⟩ x = h.val () q t ⟨e⟩ x)
    (q t : ℤ) (e : (m+1)+q=t) (x : (bar D).X q) (hx : x ∈ algebraicBarLength D n q) :
    ((maps (F.bi.asModule α hi) N).d m h').val () q t ⟨e⟩ x =
      ((maps (F.bi.asModule α hi) N).d m h).val () q t ⟨e⟩ x := by
  obtain ⟨rfl⟩ : m+q+1=t := by omega
  let y := (bar D).d q x
  have hy : y ∈ algebraicBarLength D n (q+1) := algebraicBarLength_d D n hx
  let e' : m+(q+1)=m+q+1 := by omega
  calc
    _ = (N.c ()).d (m+q) (h'.val () q (m+q) ⟨rfl⟩ x) -
          twist m (h'.val () (q+1) (m+q+1) ⟨e'⟩ y) :=
      maps_d h' () (rfl : m+q=m+q) x
    _ = (N.c ()).d (m+q) (h.val () q (m+q) ⟨rfl⟩ x) -
          twist m (h.val () (q+1) (m+q+1) ⟨e'⟩ y) :=
      congrArg₂ (fun z w => (N.c ()).d (m+q) z - twist m w)
        (agree q (m+q) rfl x hx) (agree (q+1) (m+q+1) e' y hy)
    _ = _ := (maps_d h () (rfl : m+q=m+q) x).symm

#print axioms actualWholeBarCochain_boundary_agreesOnLength
end HigherReconstruction.Characteristic.DiagonalBar
