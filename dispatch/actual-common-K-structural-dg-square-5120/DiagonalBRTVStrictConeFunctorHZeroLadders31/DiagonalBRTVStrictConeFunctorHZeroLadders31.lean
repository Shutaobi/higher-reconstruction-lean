import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroArbitraryComp31

/-! The one common strict dg square and three-step ladder, proved
at fixed abstract Hom carriers. Each map law is applied before
the ordinary category functor is specialized. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v a b c
variable {k : Type u} [Field k]
variable {X : Type a} {Y : Type b} {Z : Type c}
variable {L M N : Table.{u,v,a} k X} {P : Table.{u,v,b} k Y} {T : Table.{u,v,c} k Z}

def strictConeHZeroTripleIso31 {f : X → Z}
    (A : Table.StrictConeFunctor31 L M id)
    (B : Table.StrictConeFunctor31 M N id)
    (C : Table.StrictConeFunctor31 N T f)
    (K : Table.StrictConeFunctor31 L T f)
    (h : ∀ U V n x, (C.map U V).app n ((B.map U V).app n ((A.map U V).app n x)) = (K.map U V).app n x) :
    strictConeFunctorHZero31 A ⋙ (strictConeFunctorHZero31 B ⋙ strictConeFunctorHZero31 C) ≅
      strictConeFunctorHZero31 K := by
  let AB := strictConeThen31 A B
  let hAB := strictConeHZeroPairIso31 A B AB (fun _ _ _ _ => rfl)
  let hABC := strictConeHZeroPairIso31 AB C K h
  exact (Functor.associator (strictConeFunctorHZero31 A) (strictConeFunctorHZero31 B)
      (strictConeFunctorHZero31 C)).symm ≪≫
    Functor.isoWhiskerRight hAB (strictConeFunctorHZero31 C) ≪≫ hABC

def strictConeHZeroSquareIso31 {f : X → Y} {g : Y → Z}
    (A : Table.StrictConeFunctor31 L M id)
    (B : Table.StrictConeFunctor31 M T (fun X => g (f X)))
    (C : Table.StrictConeFunctor31 L P f)
    (D : Table.StrictConeFunctor31 P T g)
    (h : ∀ U V n x, (B.map U V).app n ((A.map U V).app n x) =
      (D.map (f U) (f V)).app n ((C.map U V).app n x)) :
    strictConeFunctorHZero31 A ⋙ strictConeFunctorHZero31 B ≅
      strictConeFunctorHZero31 C ⋙ strictConeFunctorHZero31 D := by
  let CD := strictConeThen31 C D
  exact (strictConeHZeroPairIso31 A B CD h) ≪≫
    (strictConeHZeroPairIso31 C D CD (fun _ _ _ _ => rfl)).symm

#print axioms strictConeHZeroTripleIso31
#print axioms strictConeHZeroSquareIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
