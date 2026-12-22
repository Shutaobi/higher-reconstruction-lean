import HigherReconstruction.HHBarCharPrismPrincipalJetBilinear31
import HigherReconstruction.HHBarCharPrismPrincipalJetComplex31

/-! Finite quotient read of a two-term differential formula on a represented product. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower

universe u v
variable {R : Type u} [CommRing R] (A B C : Cochain.{u,v} R) (r : R) (p q n : ℤ)

theorem principalScalarJetBilinear_d_mk31
    (F : A.X p →ₗ[R] B.X q →ₗ[R] C.X n) (x : A.X p) (y : B.X q)
    (z w : C.X (n + 1)) (h : C.d n (F x y) = z + w) :
    (principalScalarJetCochain31 C r).d n
      (principalScalarJetBilinear31 A B C r p q n F
        (principalScalarReduction31 A r p x) (principalScalarReduction31 B r q y)) =
      principalScalarReduction31 C r (n + 1) z + principalScalarReduction31 C r (n + 1) w := by
  let D := principalScalarJetCochain31 C r
  let Q := principalScalarReduction31 C r (n + 1)
  calc
    _ = D.d n (principalScalarReduction31 C r n (F x y)) :=
      congrArg (D.d n) (principalScalarJetBilinear_mk31 A B C r p q n F x y)
    _ = Q (C.d n (F x y)) := rfl
    _ = Q (z + w) := congrArg Q h
    _ = _ := map_add Q z w

#print axioms principalScalarJetBilinear_d_mk31
end HigherReconstruction.DiagonalTower
