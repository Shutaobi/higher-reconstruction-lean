import HigherReconstruction.PeifferPeriodicRight

/-! # The periodic comparison on actual left H⁰ modules

Pull a period operator back through the actual cohomology maps of Booth's
strict dg comparison. Multiplying on the right is necessary here: it
commutes with the left H⁰-action without any centrality hypothesis.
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


def read (hi : i ≤ 0) : HHSemi.Cohom P i ≃ₗ[k] H L i :=
  (COS.identify P i).trans (LinearEquiv.ofBijective (b.xi.onH i) (b.comparison i hi))

theorem read_mk (hi : i ≤ 0) (x : HHSemi.cycles P i) :
    read b hi (HHSemi.cls P i x) = cls L i (b.xi.cycles i x) := by
  rw [read,LinearEquiv.trans_apply,COS.identify_mk]
  rfl

def read0 (a : R) : Cy L 0 :=
  b.xi.cycles 0 ⟨(h.rep a).val,(h.rep a).property,HHSemi.dQ_zero P (h.rep a).property⟩

theorem read_smul (hi : i ≤ 0) (a : R) (x : HHSemi.cycles P i) :
    letI := h.leftModule i
    read b hi (a • HHSemi.cls P i x) =
      cls L i (product (read0 h b a) (b.xi.cycles i x) (zero_add i)) := by
  letI := h.leftModule i
  have act := h.action i (h.rep a) x
  rw [h.π_rep] at act
  rw [act,read_mk]
  exact congrArg (cls L i) (Subtype.ext (map_mul b.xi.alg (h.rep a).val x.val))

def shifted (hi : i ≤ 0) (e : i+(-2)=j) : h.Graded i ≃ₗ[k] h.Graded j :=
  ((read b hi).trans (step u e)).trans (read b (by omega : j ≤ 0)).symm

theorem read_shift (hi : i ≤ 0) (e : i+(-2)=j) (x : h.Graded i) :
    read b (by omega : j ≤ 0) (shifted h b u hi e x) = step u e (read b hi x) :=
  (read b (by omega : j ≤ 0)).apply_symm_apply _

theorem shifted_smul (hi : i ≤ 0) (e : i+(-2)=j) (a : R) (x : h.Graded i) :
    shifted h b u hi e (a • x) = a • shifted h b u hi e x := by
  obtain ⟨v,rfl⟩ := HHSemi.cls_surjective P i x
  obtain ⟨w,eq⟩ := HHSemi.cls_surjective P j (shifted h b u hi e (HHSemi.cls P i v))
  have same : cls L j (b.xi.cycles j w) = cls L j (product (b.xi.cycles i v) u.x e) := by
    rw [← read_mk b (by omega : j ≤ 0),eq,read_shift,read_mk,step_mk]
  apply (read b (by omega : j ≤ 0)).injective
  rw [read_shift,read_smul h,step_mk,← eq,read_smul h]
  refine Eq.trans ?_ (prod_congr (read0 h b a) same).symm
  exact congrArg (cls L j) (Subtype.ext
    (mul_assoc (read0 h b a).val (b.xi.cycles i v).val u.x.val))

def move (hi : i ≤ 0) (e : i+(-2)=j) : h.Graded i ≃ₗ[R] h.Graded j where
  toAddEquiv := (shifted h b u hi e).toAddEquiv
  map_smul' := shifted_smul h b u hi e

#print axioms read_smul
#print axioms move
end HigherReconstruction.PeifferBar.NCCR

