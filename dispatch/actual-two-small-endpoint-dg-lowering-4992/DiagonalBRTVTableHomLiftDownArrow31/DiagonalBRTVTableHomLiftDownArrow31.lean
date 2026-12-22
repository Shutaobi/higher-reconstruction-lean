import HigherReconstruction.DiagonalBRTVTableHomLiftDownChain31

/-! Lower a *given* strict all-degree arrow between two actual
Hom-lifted small tables. This is conjugation by the component ULift
isomorphisms, not construction of an arrow by using an H-zero functor
or resizing an intrinsically large intermediate category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u v w
variable {k : Type u} [Field k] {O : Type w} {D E : Table.{u,v,w} k O}
variable (f : (liftTable D).Arrow (liftTable E))

def downArrow31 : D.Arrow E where
  f a b := downChain31 (f.f a b)
  one a := congrArg ULift.down (f.one a)
  mul := by
    intro a b c p q n e x y
    exact congrArg ULift.down (f.mul e (ULift.up x) (ULift.up y))
  quasi a b := downChain_quasi31 (f.f a b) (f.quasi a b)

theorem downArrow_apply31 (a b : O) (n : ℤ) (x : (D.hom a b).X n) :
    ((downArrow31 f).f a b).app n x = ((f.f a b).app n (ULift.up x)).down := rfl

#print axioms downArrow31
#print axioms downArrow_apply31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
