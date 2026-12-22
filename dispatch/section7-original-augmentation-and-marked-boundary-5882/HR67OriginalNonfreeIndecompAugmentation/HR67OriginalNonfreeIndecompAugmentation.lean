import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.PeifferNodeBasic
import HigherReconstruction.JKOriginal
import HigherReconstruction.NBRoot

/-! The actual nonfree indecomposable summand of the single-curve
argument has no rank-one free corner. This supplies the missing
module-theoretic applicability assumption of the already checked
original two-block augmentation; no geometry or original Ginzburg
model is assumed to have been constructed by this lemma. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual.GZ.Jacobi
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open Moser.InverseLimit (AffineNullstellensatz)

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

private def originalSingleCurveCornerKernelProjection (C₀ : Corner R M) :
    M →ₗ[R] LinearMap.ker C₀.p :=
  (LinearMap.id - C₀.j.comp C₀.p).codRestrict (LinearMap.ker C₀.p) (fun x => by
    change C₀.p (x - C₀.j (C₀.p x)) = 0
    rw [map_sub, C₀.split, sub_self])

/-- Split off the literal image of the original Corner.j. -/
def originalSingleCurveCornerProduct (C₀ : Corner R M) :
    M ≃ₗ[R] R × LinearMap.ker C₀.p := by
  refine LinearEquiv.ofBijective (C₀.p.prod (originalSingleCurveCornerKernelProjection C₀)) ⟨?_, ?_⟩
  · intro x y e
    have hp : C₀.p x = C₀.p y :=
      congrArg (fun w : R × LinearMap.ker C₀.p => w.1) e
    have hk : x - C₀.j (C₀.p x) = y - C₀.j (C₀.p y) :=
      congrArg (fun w : R × LinearMap.ker C₀.p => w.2.val) e
    rw [hp] at hk
    calc
      x = (x - C₀.j (C₀.p y)) + C₀.j (C₀.p y) := (sub_add_cancel _ _).symm
      _ = (y - C₀.j (C₀.p y)) + C₀.j (C₀.p y) :=
        congrArg (fun w : M => w + C₀.j (C₀.p y)) hk
      _ = y := sub_add_cancel _ _
  · rintro ⟨r,z⟩
    let x : M := C₀.j r + z.val
    have hz : C₀.p z.val = 0 := LinearMap.mem_ker.mp z.property
    have hp : C₀.p x = r := by
      change C₀.p (C₀.j r + z.val) = r
      rw [map_add, C₀.split, hz, add_zero]
    refine ⟨x, Prod.ext hp (Subtype.ext ?_)⟩
    change x - C₀.j (C₀.p x) = z.val
    rw [hp]
    change C₀.j r + z.val - C₀.j r = z.val
    rw [add_comm (C₀.j r) z.val, add_sub_cancel_right]

theorem originalNonfreeIndecomp_noCorner [Nontrivial R]
    (indecomp : ResidueDual.Node.Indecomp R M) (nonfree : ¬ Module.Free R M) :
    IsEmpty (Corner R M) := by
  refine ⟨fun C₀ => ?_⟩
  let e := originalSingleCurveCornerProduct C₀
  rcases indecomp.2 R (LinearMap.ker C₀.p) e with hR | hK
  · letI : Subsingleton R := hR
    exact (zero_ne_one (Subsingleton.elim (0 : R) 1))
  · letI : Subsingleton (LinearMap.ker C₀.p) := hK
    have hinj : Function.Injective C₀.p := by
      intro x y h
      apply e.injective
      exact Prod.ext h (Subsingleton.elim _ _)
    have hsur : Function.Surjective C₀.p := fun r => ⟨C₀.j r,C₀.split r⟩
    exact nonfree (Module.Free.of_equiv (LinearEquiv.ofBijective C₀.p ⟨hinj, hsur⟩).symm)

variable {k : Type} [Field k] [CharZero k] [Algebra k R] [Module k M]
    [IsScalarTower k R M] [Module.Finite R M] [Nontrivial R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

/-- The literal H⁰ input of the checked listed application is needed on
the unique canonical augmentation of the actual one-block M only. -/
theorem originalSingleCurveListedAugmentation_of_nonfreeIndecomp
    (indecomp : ResidueDual.Node.Indecomp R M) (nonfree : ¬ Module.Free R M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (nul : AffineNullstellensatz k) (listed : Single.Listed k (Stable R M)) :
    ∃ D : EndAugmented (k:=k) (Blocks.oneBlock R M),
      (∀ D', D' = D) ∧
      ((∃ D', Nonempty (OriginalSingleCurveHZeroInput (Blocks.oneBlock R M) res D')) ↔
        Nonempty (OriginalSingleCurveHZeroInput (Blocks.oneBlock R M) res D)) := by
  have nf := originalNonfreeIndecomp_noCorner indecomp nonfree
  obtain ⟨D, unique, _⟩ := Blocks.prescribed nf res (rootCondition nul) listed
  refine ⟨D,unique,⟨?_,fun h => ⟨D,h⟩⟩⟩
  rintro ⟨D',h⟩
  exact (congrArg (fun E : EndAugmented (k:=k) (Blocks.oneBlock R M) =>
    Nonempty (OriginalSingleCurveHZeroInput (Blocks.oneBlock R M) res E)) (unique D')).mp h

#print axioms originalNonfreeIndecomp_noCorner
#print axioms originalSingleCurveListedAugmentation_of_nonfreeIndecomp
end HigherReconstruction.FiniteQuotient.Recognition
end
