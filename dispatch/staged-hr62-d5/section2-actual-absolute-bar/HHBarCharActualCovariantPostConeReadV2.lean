import HigherReconstruction.DiagonalInjectiveInverse
import HigherReconstruction.DiagonalConeTriangle

/-! The target of the covariant cone comparison is the ordinary
mapping cone of the existing postcomposition on these exact complexes. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalTriangle

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualCovariantPostLinear_at {m q t : ℤ} (z : (maps P M).X m)
    (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    ((postLinear P f).app m z).val X q t ⟨e⟩ x =
      (f.atObj X).app t (z.val X q t ⟨e⟩ x) := by
  calc
    _ = (closedMap f).val X t t ⟨zero_add t⟩ (z.val X q t ⟨e⟩ x) :=
      times_at (zero_add m) (closedMap f) z X e e x
    _ = _ := rfl

theorem actualCovariantPostCone_d (m : ℤ) (a : (maps P N).X m) (b : (maps P M).X (m+1)) :
    (mappingCone (postLinear P f)).d m (a,b) =
      ((maps P N).d m a + (postLinear P f).app (m+1) b,
        -((maps P M).d (m+1) b)) := rfl

#print axioms actualCovariantPostLinear_at
#print axioms actualCovariantPostCone_d
end HigherReconstruction.DiagonalEnriched
