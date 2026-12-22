import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZero31

/-! The two concrete ordinary Hom-up functors lift the same
original closed representatives. This is equality of functors
on all literal H⁰ arrows, useful for the actual normalization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (exacts cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

theorem liftTableHZeroUp_eq_liftOriginal31 :
    liftTableHZeroUp31 L = liftOriginalHZeroFunctor31 L := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  obtain ⟨z,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
  change liftHZeroEquiv31 L A.val B.val (cls (L.hom A.val B.val) 0 z) =
    liftHGradeEquiv31 (L.hom A.val B.val) 0 (cls (L.hom A.val B.val) 0 z)
  rw [liftHZeroEquiv31_cls,liftHGradeEquiv31_cls]

#print axioms liftTableHZeroUp_eq_liftOriginal31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
