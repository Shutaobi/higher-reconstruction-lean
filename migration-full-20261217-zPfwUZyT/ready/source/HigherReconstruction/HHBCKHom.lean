import HigherReconstruction.HHBCKSpace
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Linear.Basic

/-! The linear structure on the literal homotopy category is transferred
from an explicit quotient of linear maps, not from the Ext answer. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {P : DGSide M Q}
  {V W X Y : Obj P}

instance : Preadditive (Obj P) where
  homGroup X Y := (nativeHom X Y).addCommGroup
  add_comp := by
    intro X Y Z f g h
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        induction h using Quotient.inductionOn with
        | _ h =>
          change asClass ((Closed.ofVector (f.vector+g.vector)).comp h) =
            asClass (Closed.ofVector ((f.comp h).vector+(g.comp h).vector))
          apply congrArg asClass
          apply Closed.ext
          apply LinearMap.ext
          intro x
          change h.f (f.f x + g.f x) = h.f (f.f x) + h.f (g.f x)
          exact map_add _ _ _
  comp_add := by
    intro X Y Z f g h
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        induction h using Quotient.inductionOn with
        | _ h =>
          change asClass (f.comp (Closed.ofVector (g.vector+h.vector))) =
            asClass (Closed.ofVector ((f.comp g).vector+(f.comp h).vector))
          exact congrArg asClass (Closed.ext rfl)

instance : Linear k (Obj P) where
  homModule X Y := Equiv.module k (nativeHom X Y)
  smul_comp := by
    intro X Y Z c f g
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        change asClass ((Closed.ofVector (c • f.vector)).comp g) =
          asClass (Closed.ofVector (c • (f.comp g).vector))
        apply congrArg asClass
        apply Closed.ext
        apply LinearMap.ext
        intro x
        change g.f (c • f.f x) = c • g.f (f.f x)
        exact map_smul _ _ _
  comp_smul := by
    intro X Y Z f c g
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        change asClass (f.comp (Closed.ofVector (c • g.vector))) =
          asClass (Closed.ofVector (c • (f.comp g).vector))
        exact congrArg asClass (Closed.ext rfl)

theorem asClass_add (f g : Closed X Y) :
    asClass f + asClass g = asClass (Closed.ofVector (f.vector + g.vector)) := rfl

theorem asClass_smul (a : k) (f : Closed X Y) :
    a • asClass f = asClass (Closed.ofVector (a • f.vector)) := rfl

#print axioms asClass_add
#print axioms asClass_smul
end HigherReconstruction.HHBarMap.LiteralK
end
