import HigherReconstruction.DiagonalConeTriangle

/-! Read the two signed components of a nullhomotopy row into the
literal native mapping cone. The row is on the actual target summand. -/

namespace HigherReconstruction.DiagonalTriangle

open DiagonalTower (Chain Cochain)

universe u v

theorem mappingCone_targetNullRow_readsLift31
    {R : Type u} [CommRing R] {P A B : Cochain.{u, v} R}
    (s : Chain A B) (g : Chain P B) (n : ℤ)
    (h : P.X (n + 1) →ₗ[R] (mappingCone s).X n)
    (hNext : P.X (n + 1 + 1) →ₗ[R] (mappingCone s).X (n + 1))
    (x : P.X (n + 1))
    (hRow : (show (mappingCone s).X (n + 1) from (g.app (n + 1) x, 0)) =
      (mappingCone s).d n (h x) + hNext (P.d (n + 1) x)) :
    (A.d (n + 1) (h x).2 = (hNext (P.d (n + 1) x)).2) ∧
      (s.app (n + 1) (h x).2 - g.app (n + 1) x =
        B.d n (-((h x).1)) + -((hNext (P.d (n + 1) x)).1)) := by
  constructor
  · have hSecond : (0 : A.X (n + 1 + 1)) =
        -(A.d (n + 1) (h x).2) + (hNext (P.d (n + 1) x)).2 :=
      congrArg (fun z : (mappingCone s).X (n + 1) => z.2) hRow
    calc
      A.d (n + 1) (h x).2 = A.d (n + 1) (h x).2 + 0 := (add_zero _).symm
      _ = A.d (n + 1) (h x).2 +
          (-(A.d (n + 1) (h x).2) + (hNext (P.d (n + 1) x)).2) :=
        congrArg (fun y : A.X (n + 1 + 1) => A.d (n + 1) (h x).2 + y) hSecond
      _ = _ := by rw [← add_assoc, add_neg_cancel, zero_add]
  · have hFirst : g.app (n + 1) x =
        B.d n (h x).1 + s.app (n + 1) (h x).2 + (hNext (P.d (n + 1) x)).1 :=
      congrArg (fun z : (mappingCone s).X (n + 1) => z.1) hRow
    rw [map_neg, hFirst]
    abel

#print axioms mappingCone_targetNullRow_readsLift31

end HigherReconstruction.DiagonalTriangle
