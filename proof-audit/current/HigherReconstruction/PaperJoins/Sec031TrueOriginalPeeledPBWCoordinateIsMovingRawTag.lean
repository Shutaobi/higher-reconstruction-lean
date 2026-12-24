import HigherReconstruction.PaperJoins.Sec031NativeMultisourceLaurent

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- Exact coordinate shift on the actual PBW basis. This identifies
a peeled graph coefficient with the moving-tag read of its unpeeled
raw9 array, rather than just producing a scalar of an auxiliary vector. -/
theorem actualPeeledCoordAtMovingTag31 (P : Palette k I) (a : P.S)
    (r T : ℤ) (x : Exterior k I) :
    P.basic.coord (a,r) (period k (-T) • x) = P.basic.repr x (a,r+T) := by
  let f := (P.basic.coord (a,r)).comp
    (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.scale k I (-T))
  let g := P.basic.coord (a,r+T)
  have h : f = g := by
    apply P.basic.ext
    rintro ⟨b,s⟩
    have move : period k (-T) • P.basic (b,s) = P.basic (b,-T+s) := by
      rw [P.basic_eq (b,s),P.basic_eq (b,-T+s)]
      change period k (-T) • (period k s • b.val) = period k (-T+s) • b.val
      rw [← mul_smul,periods]
    change P.basic.coord (a,r) (period k (-T) • P.basic (b,s)) =
      P.basic.coord (a,r+T) (P.basic (b,s))
    rw [move]
    change P.basic.repr (P.basic (b,-T+s)) (a,r) =
      P.basic.repr (P.basic (b,s)) (a,r+T)
    rw [P.basic.repr_self,P.basic.repr_self,Finsupp.single_apply,Finsupp.single_apply]
    have he : (b,-T+s) = (a,r) ↔ (b,s) = (a,r+T) := by
      simp only [Prod.mk.injEq]
      constructor <;> rintro ⟨u,v⟩ <;> exact ⟨u,by omega⟩
    simp only [he]
  exact DFunLike.congr_fun h x

#print axioms actualPeeledCoordAtMovingTag31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
end
