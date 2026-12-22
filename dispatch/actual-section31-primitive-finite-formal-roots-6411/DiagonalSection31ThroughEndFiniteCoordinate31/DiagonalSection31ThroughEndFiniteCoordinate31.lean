import HigherReconstruction.DiagonalKSThrough

/-! The actual graded Krull--Schmidt factorization detects an entire
degree-zero end class by its finite matrix of homogeneous coefficients.
Both composition orders use the actual KS arrows and degrees. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalCurved DiagonalTower DiagonalWeights
open scoped BigOperators

universe u w
variable {A : Type u} [CommRing A] {p : FormalDiagonalHessian.Periodic A} {U V : DiagonalRight.Probe A p}
  {B : Type w} [Fintype B] (a : Through U V B)

def Through.endRead31 (b c : B) : Hom U U 0 →+ Hom V V (a.i b + a.j c) :=
  let g : Hom U V (a.i b) →+ Hom V V (a.i b + a.j c) := pre rfl (a.g c)
  g.comp (post (add_zero _) (a.f b))

theorem Through.endRead_apply31 (b c : B) (z : Hom U U 0) :
    a.endRead31 b c z = comp rfl (comp (add_zero _) (a.f b) z) (a.g c) := rfl

def Through.endReadClose31 (b c : B) (z : Hom U U 0) : Hom U U 0 :=
  comp (a.e b) (a.g b)
    (comp (show (a.i b + a.j c) + a.i c = a.i b from by
      have h := a.e c
      omega) (a.endRead31 b c z) (a.f c))

theorem Through.endReadClose_eq31 (b c : B) (z : Hom U U 0) :
    a.endReadClose31 b c z =
      comp (zero_add 0) (comp (zero_add 0) (comp (a.e b) (a.g b) (a.f b)) z)
        (comp (a.e c) (a.g c) (a.f c)) := by
  have d : (a.i b + a.j c) + a.i c = a.i b := by
    have h := a.e c
    omega
  let x : Hom U V (a.i b) := comp (add_zero _) (a.f b) z
  let y : Hom U U 0 := comp (a.e c) (a.g c) (a.f c)
  change comp (a.e b) (a.g b) (comp d (a.endRead31 b c z) (a.f c)) = _
  rw [a.endRead_apply31]
  change comp (a.e b) (a.g b) (comp d (comp rfl x (a.g c)) (a.f c)) = _
  calc
    _ = comp (a.e b) (a.g b) (comp (add_zero _) x y) :=
      congrArg (comp (a.e b) (a.g b)) (reassoc rfl d (a.e c) (add_zero _) x (a.g c) (a.f c))
    _ = comp (zero_add 0) (comp (a.e b) (a.g b) x) y :=
      (reassoc (a.e b) (zero_add 0) (add_zero _) (a.e b) (a.g b) x y).symm
    _ = _ := congrArg (fun h => comp (zero_add 0) h y)
      ((reassoc (a.e b) (zero_add 0) (add_zero _) (a.e b) (a.g b) (a.f b) z).symm)

theorem Through.endRead_detect_zero31 (z : Hom U U 0)
    (h : ∀ b c, a.endRead31 b c z = 0) : z=0 := by
  let e : B → Hom U U 0 := fun b => comp (a.e b) (a.g b) (a.f b)
  have back : (∑ b, e b) = ident U := a.back
  have t : (∑ b, ∑ c, a.endReadClose31 b c z) = z := by
    calc
      _ = ∑ b, ∑ c, comp (zero_add 0) (comp (zero_add 0) (e b) z) (e c) := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        exact a.endReadClose_eq31 b c z
      _ = ∑ b, comp (zero_add 0) (comp (zero_add 0) (e b) z) (∑ c, e c) := by
        apply Finset.sum_congr rfl
        intro b _
        exact (comp_sum (zero_add 0) (comp (zero_add 0) (e b) z) e).symm
      _ = comp (zero_add 0) (∑ b, comp (zero_add 0) (e b) z) (∑ c, e c) :=
        (sum_comp (zero_add 0) (fun b => comp (zero_add 0) (e b) z) (∑ c, e c)).symm
      _ = z := by rw [← sum_comp (zero_add 0) e z,back,(units z).1,(units z).2]
  refine t.symm.trans ?_
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  rw [Through.endReadClose31,h b c,zero_comp,comp_zero]

#print axioms Through.endRead31
#print axioms Through.endReadClose_eq31
#print axioms Through.endRead_detect_zero31
end HigherReconstruction.PointRecovery.KS
end
