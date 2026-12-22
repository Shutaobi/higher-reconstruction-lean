import HigherReconstruction.DiagonalWalkActualTensorDFaces31

/-! Read the established native tensor differential at the actual
shape and tuple of an original Walk. The value is at the very same
word, using the native fill/read-back, not a chosen representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
  {x y : S} {r n : ℤ}

theorem nativeHochShapeOf_degree21 (a : Walk L x y) :
    nativeHochDeg31 (nativeHochShapeOf31 a) = a.deg :=
  (nativeHochFill_deg31 (nativeHochShapeOf31 a) (nativeHochValues31 a)).symm.trans
    (congrArg Walk.deg (nativeHochFill_values31 a))

private theorem rhsOriginalWalk_congr21 (f : TermsAt L r) {a b : Walk L x y}
    {ha : a.deg+r+1=n} {hb : b.deg+r+1=n} (h : a=b) :
    rhs f a ha = rhs f b hb := by
  subst b
  rfl

theorem nativeHochActualTensorD_onWalk21 (f : multilinearTerms31 L r) (a : Walk L x y)
    (h : a.deg+r=n) :
    let s := nativeHochShapeOf31 a
    let z := nativeHochValues31 a
    let e : nativeHochDeg31 s+(r+1)=n+1 :=
      (congrArg (fun j : ℤ => j+(r+1)) (nativeHochShapeOf_degree21 a)).trans
        ((add_assoc a.deg r 1).symm.trans (congrArg (·+1) h))
    (e ▸ ((nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)) x y s
      (nativeHochPureTensor31 s z)) =
      (L.hom x y).d n (rawCoeff31 f.val a h) -
        rhs (n:=n+1) (rawCoeff31 f.val) a (congrArg (·+1) h) := by
  intro s z e
  have e₀ : nativeHochDeg31 s+r=n :=
    (congrArg (·+r) (nativeHochShapeOf_degree21 a)).trans h
  have hFill : nativeHochFill31 L s z = a := nativeHochFill_values31 a
  have hOut : (L.hom x y).d n
      (rawCoeff31 f.val (nativeHochFill31 L s z) (by simpa only [hFill] using h)) =
      (L.hom x y).d n (rawCoeff31 f.val a h) :=
    congrArg ((L.hom x y).d n) (term_congr (rawCoeff31 f.val) hFill)
  have hRhs : rhs (n:=n+1) (rawCoeff31 f.val) (nativeHochFill31 L s z)
      (by simpa only [hFill] using congrArg (·+1) h) =
      rhs (n:=n+1) (rawCoeff31 f.val) a (congrArg (·+1) h) :=
    rhsOriginalWalk_congr21 (rawCoeff31 f.val) hFill
  exact (nativeHochActualTensorD_standard31 f s z e₀).trans
    (congrArg₂ (fun d g : (L.hom x y).X (n+1) => d-g) hOut hRhs)

#print axioms nativeHochShapeOf_degree21
#print axioms nativeHochActualTensorD_onWalk21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
