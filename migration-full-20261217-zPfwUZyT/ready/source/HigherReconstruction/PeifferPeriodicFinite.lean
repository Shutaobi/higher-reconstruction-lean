import HigherReconstruction.PeifferPeriodicTransfer

/-! # The entire nonpositive tower from H⁰ and H⁻¹

Every even term is isomorphic as a left A-module to the regular
module, every odd term to H⁻¹. The periodic target is unbounded and
is used only through its two explicit period cycles and Booth comparison.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

open HHBarMap.DGSide BarCoderivation BarDesuspension Periodic
variable {k : Type u} [Field k] {L : AlgebraDG k} {s t i j : ℤ}

variable {Q I R : Type u} [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  {U : Model k I R} {P : DGSide U Q} (h : HHSemi.Presents P)
  (b : Booth (COS.side P) L) (u : PeriodUnit L (-2))


def generator : HHSemi.cycles P 0 := ⟨1,P.one_weight,HHSemi.dQ_zero P P.one_weight⟩

def regular : R →ₗ[R] h.Graded 0 :=
  LinearMap.id.smulRight (HHSemi.cls P 0 generator)

theorem regular_mk (x : HHSemi.cycles P 0) :
    regular h (P.π x.val) = HHSemi.cls P 0 x := by
  let a : P.weight 0 := ⟨x.val,x.property.1⟩
  exact (h.action 0 a generator).trans
    (congrArg (HHSemi.cls P 0) (Subtype.ext (mul_one x.val)))

def regularIso : R ≃ₗ[R] h.Graded 0 := by
  refine LinearEquiv.ofBijective (regular h) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    obtain ⟨a,rfl⟩ := h.surj r
    let z : HHSemi.cycles P 0 := ⟨a.val,a.property,HHSemi.dQ_zero P a.property⟩
    change regular h (P.π z.val) = 0 at hr
    rw [regular_mk,HHSemi.cls_zero] at hr
    obtain ⟨y,_,hy⟩ := hr
    exact (congrArg P.π hy.symm).trans (P.π_dQ y)
  · intro w
    obtain ⟨x,rfl⟩ := HHSemi.cls_surjective P 0 w
    exact ⟨_,regular_mk h x⟩

include b u in
theorem iterate (hi : i ≤ 0) (n : ℕ) (e : i-2*(n:ℤ)=j) :
    Nonempty (h.Graded i ≃ₗ[R] h.Graded j) := by
  induction n generalizing j with
  | zero =>
    have eq : i=j := by omega
    rw [← eq]
    exact ⟨LinearEquiv.refl R (h.Graded i)⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih (j:=i-2*(n:ℤ)) rfl
    exact ⟨f.trans (move h b u (by omega) (by omega))⟩

include b u in
theorem even (hi : i ≤ 0) (ev : i % 2 = 0) :
    Nonempty (R ≃ₗ[R] h.Graded i) := by
  obtain ⟨e⟩ := iterate h b u (i:=0) (j:=i) le_rfl ((-i).toNat/2) (by omega)
  exact ⟨(regularIso h).trans e⟩

include b u in
theorem odd (hi : i ≤ 0) (od : i % 2 ≠ 0) :
    Nonempty (h.Graded (-1) ≃ₗ[R] h.Graded i) :=
  iterate h b u (by decide) ((-i).toNat/2) (by omega)

include b u in
theorem finite (minus : Module.Finite R (h.Graded (-1))) (i : ℤ) (hi : i ≤ 0) :
    Module.Finite R (h.Graded i) := by
  by_cases ev : i%2=0
  · obtain ⟨e⟩ := even h b u hi ev
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  · obtain ⟨e⟩ := odd h b u hi ev
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

#print axioms regularIso
#print axioms iterate
#print axioms finite
end HigherReconstruction.PeifferBar.NCCR

