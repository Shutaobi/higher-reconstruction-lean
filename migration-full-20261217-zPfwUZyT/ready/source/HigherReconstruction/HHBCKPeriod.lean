import HigherReconstruction.HHPeriodProduct
import HigherReconstruction.KEFrame

/-! §5.3, TeX 1565–1578, 2312–2318. Booth 7.1.1 is a *cohomological*
unit of degree −2; it is not a second conclusion of the comparison in
Booth 6.4.6. Here products are descended from the actual cycles, and
both inverse equations are lifted to actual boundaries in degree −1. -/
noncomputable section
namespace HigherReconstruction.Periodic
open HHPrimitive.COS HHBarMap.DGSide
universe u
variable {k : Type u} [Field k] {A : AlgebraDG k} {i j l : ℤ}

namespace HProduct

def representative (x : H A i) : Cy A i :=
  Classical.choose ((At.boundaries A.W A.d i).mkQ_surjective x)

theorem read (x : H A i) : cls A i (representative x) = x :=
  Classical.choose_spec ((At.boundaries A.W A.d i).mkQ_surjective x)

def mul (x : H A i) (y : H A j) (e : i + j = l) : H A l :=
  cls A l (product (representative x) (representative y) e)

theorem eval (x : Cy A i) (y : Cy A j) (e : i + j = l) :
    mul (cls A i x) (cls A j y) e = cls A l (product x y e) :=
  product_congr e (read (cls A i x)) (read (cls A j y))

end HProduct

/-- The two inverse identities in the graded cohomology ring itself.
Neither choices of representatives nor nullhomotopies enter this statement. -/
def CohomPeriod (A : AlgebraDG k) (i : ℤ) : Prop :=
  ∃ (x : H A i) (y : H A (-i)),
    HProduct.mul x y (add_neg_cancel i) = cls A 0 (unitCy A) ∧
    HProduct.mul y x (neg_add_cancel i) = cls A 0 (unitCy A)

theorem cohomPeriod_iff : CohomPeriod A i ↔ Nonempty (PeriodUnit A i) := by
  constructor
  · rintro ⟨x,y,xy,yx⟩
    refine ⟨⟨HProduct.representative x, HProduct.representative y, ?_, ?_⟩⟩
    · exact (cls_eq (product (HProduct.representative x) (HProduct.representative y)
        (add_neg_cancel i)) (unitCy A)).mp xy
    · exact (cls_eq (product (HProduct.representative y) (HProduct.representative x)
        (neg_add_cancel i)) (unitCy A)).mp yx
  · rintro ⟨p⟩
    refine ⟨cls A i p.x,cls A (-i) p.y,?_,?_⟩
    · exact (HProduct.eval p.x p.y (add_neg_cancel i)).trans
        (product_one p.x p.y (add_neg_cancel i) p.xy)
    · exact (HProduct.eval p.y p.x (neg_add_cancel i)).trans
        (product_one p.y p.x (neg_add_cancel i) p.yx)

#print axioms HProduct.read
#print axioms HProduct.eval
#print axioms cohomPeriod_iff
end HigherReconstruction.Periodic
end

/-! TeX 1565–1578, 2313–2317. The period at M is transported to
the actual image of the free right module under the very same enhanced
action which gives the comparison. The identification uses Λe ≃ T × M
and the zero free summand. It does not identify dg algebras by fiat. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.FreeComponent
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open Periodic.Cat Periodic.Cat.DG
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k T M V : Type u} [Field k] [CommRing T] [Algebra k T]
  [AddCommGroup M] [Module T M] [Module.Finite T M] [Module k M] [IsScalarTower k T M]
  [AddCommGroup V] [Module T V] [Module.Finite T V]
  {K : Cat.Perfect.{u,v} k} {e : V ≃ₗ[T] (T × M)} (r : FreeComponent K e)

theorem period_of_reduced {i : ℤ} :
    CohomPeriod (r.sg.B.endDG (r.Γ M)) i ↔ CohomPeriod r.endpoint i := by
  rw [cohomPeriod_iff,cohomPeriod_iff]
  exact ⟨fun ⟨p⟩ => r.sg.B.transfer_period r.reduced p,
    fun ⟨p⟩ => r.sg.B.transfer_period r.reduced.back0 p⟩

#print axioms period_of_reduced
end HigherReconstruction.PeifferBar.Adjoined.FreeComponent
end
