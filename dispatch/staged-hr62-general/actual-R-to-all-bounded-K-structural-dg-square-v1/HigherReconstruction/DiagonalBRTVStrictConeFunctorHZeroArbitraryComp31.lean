import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! Compose actual dg chain maps, then compare the exact H⁰
functors without unfolding any specialized quotient. The object
maps may change the label type. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (cls exacts onH onH_cls)
universe u v a b c
variable {k : Type u} [Field k]
variable {X : Type a} {Y : Type b} {Z : Type c}
variable {L : Table.{u,v,a} k X} {M : Table.{u,v,b} k Y} {N : Table.{u,v,c} k Z}
variable {f : X → Y} {g : Y → Z}
variable (G : Table.StrictConeFunctor31 L M f) (H : Table.StrictConeFunctor31 M N g)

def strictConeThen31 : Table.StrictConeFunctor31 L N (fun A => g (f A)) where
  map A B := Chain.comp (H.map (f A) (f B)) (G.map A B)
  unit A := (congrArg ((H.map (f A) (f A)).app 0) (G.unit A)).trans (H.unit (f A))
  comp := by
    intro A B C p q n e x y
    exact (congrArg ((H.map (f A) (f C)).app n) (G.comp e x y)).trans
      (H.comp e ((G.map B C).app p x) ((G.map A B).app q y))

def strictConeHZeroPairIso31
    (K : Table.StrictConeFunctor31 L N (fun A => g (f A)))
    (h : ∀ A B n x, (H.map (f A) (f B)).app n ((G.map A B).app n x) = (K.map A B).app n x) :
    strictConeFunctorHZero31 G ⋙ strictConeFunctorHZero31 H ≅ strictConeFunctorHZero31 K :=
  NatIso.ofComponents (fun A => Iso.refl (⟨g (f A.val)⟩ : Table.OriginalHZeroObj31 N)) (by
    intro A B x
    let J := strictConeFunctorHZero31 G ⋙ strictConeFunctorHZero31 H
    let P := strictConeFunctorHZero31 K
    have hm : J.map x = P.map x := by
      obtain ⟨z,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective x
      change onH (H.map (f A.val) (f B.val)) 0 (onH (G.map A.val B.val) 0
        (cls (L.hom A.val B.val) 0 z)) = onH (K.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 z)
      simp only [onH_cls]
      exact congrArg (cls (N.hom (g (f A.val)) (g (f B.val))) 0)
        (Subtype.ext (h A.val B.val 0 z.val))
    have hr : J.map x ≫ 𝟙 (J.obj B) = J.map x := CategoryTheory.Category.comp_id _
    have hl : 𝟙 (P.obj A) ≫ P.map x = P.map x := CategoryTheory.Category.id_comp _
    exact hr.trans (hm.trans hl.symm))

#print axioms strictConeThen31
#print axioms strictConeHZeroPairIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
