import HigherReconstruction.PeifferCountRectangularMatrix21
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Lift a specified original factor differential without changing
its index type, weights, or curvature. A lifted potential is fixed
before these local coefficient certificates are used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v w
variable {k : Type u} {I : Type v} [Field k]

def LiteralTreeLiftedPotential21 (F : MvPowerSeries I k) (L : Subfield k) :=
  {f : MvPowerSeries I L // MvPowerSeries.map L.subtype f = F}

variable {F : MvPowerSeries I k} (Q : Factor (MvPowerSeries I k) F)
variable (L : Subfield k) (f : LiteralTreeLiftedPotential21 F L)

open scoped Classical in
structure LiteralTreeCoefficientFactor21 where
  D : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L)
  read : D.map (MvPowerSeries.map L.subtype) = Q.D
  odd : D ∈ Q.size.entries Q.size (MvPowerSeries I L) 1
  square : D * D = f.val • (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L))

namespace LiteralTreeCoefficientFactor21
variable {Q L f}

def factor21 (d : LiteralTreeCoefficientFactor21 Q L f) : Factor (MvPowerSeries I L) f.val :=
  ⟨Q.size,d.D,d.odd,d.square⟩

theorem mapProduct_read21 {A B C : Type w} [Fintype B]
    {x : Matrix A B (MvPowerSeries I L)} {y : Matrix B C (MvPowerSeries I L)}
    {X : Matrix A B (MvPowerSeries I k)} {Y : Matrix B C (MvPowerSeries I k)}
    (hx : x.map (MvPowerSeries.map L.subtype) = X)
    (hy : y.map (MvPowerSeries.map L.subtype) = Y) :
    (x * y).map (MvPowerSeries.map L.subtype) = X * Y := by
  calc
    _ = x.map (MvPowerSeries.map L.subtype) * y.map (MvPowerSeries.map L.subtype) := by
      ext i j : 1
      change MvPowerSeries.map L.subtype ((x * y) i j) =
        (x.map (MvPowerSeries.map L.subtype) * y.map (MvPowerSeries.map L.subtype)) i j
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    _ = _ := by rw [hx,hy]

theorem matrixCoefficient_injective21 {A B : Type w} :
    Function.Injective (fun x : Matrix A B (MvPowerSeries I L) =>
      x.map (MvPowerSeries.map L.subtype)) :=
  fun _ _ e => Matrix.ext fun i j =>
    series_injective L.subtype (congrArg (fun M : Matrix A B (MvPowerSeries I k) => M i j) e)

theorem matrixGrade_of_read21 (S T : Shape) (n : ℤ)
    {x : Matrix T.idx S.idx (MvPowerSeries I L)} {X : Matrix T.idx S.idx (MvPowerSeries I k)}
    (hx : x.map (MvPowerSeries.map L.subtype) = X) (hX : X ∈ S.entries T (MvPowerSeries I k) n) :
    x ∈ S.entries T (MvPowerSeries I L) n := by
  intro i j e
  have he : MvPowerSeries.map L.subtype (x i j) = X i j :=
    congrArg (fun M : Matrix T.idx S.idx (MvPowerSeries I k) => M i j) hx
  exact series_injective L.subtype (he.trans ((hX i j e).trans (map_zero _).symm))

theorem cover_factor21 [Finite I] (Q : Factor (MvPowerSeries I k) F) :
    Cover (fun L : Subfield k => ∀ f : LiteralTreeLiftedPotential21 F L,
      Nonempty (LiteralTreeCoefficientFactor21 Q L f)) := by
  refine (Cover.rectangularMatrix21 Q.D).imp ?_
  intro L
  rintro ⟨d,hd⟩ f
  classical
  refine ⟨⟨d,hd,matrixGrade_of_read21 Q.size Q.size 1 hd Q.odd,?_⟩⟩
  apply matrixCoefficient_injective21 (L:=L)
  have rhs :
      (f.val • (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L))).map
        (MvPowerSeries.map L.subtype) =
      F • (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I k)) := by
    ext i j : 1
    change MvPowerSeries.map L.subtype
        (f.val * (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I L)) i j) =
      F * (1 : Matrix Q.size.idx Q.size.idx (MvPowerSeries I k)) i j
    rw [map_mul,f.property]
    by_cases e : i=j <;> simp [Matrix.one_apply,e]
  exact (mapProduct_read21 hd hd).trans (Q.square.trans rhs.symm)

#print axioms LiteralTreeLiftedPotential21
#print axioms factor21
#print axioms mapProduct_read21
#print axioms matrixCoefficient_injective21
#print axioms matrixGrade_of_read21
#print axioms cover_factor21
end LiteralTreeCoefficientFactor21
end HigherReconstruction.PointRecovery.Morita.Z2
end
