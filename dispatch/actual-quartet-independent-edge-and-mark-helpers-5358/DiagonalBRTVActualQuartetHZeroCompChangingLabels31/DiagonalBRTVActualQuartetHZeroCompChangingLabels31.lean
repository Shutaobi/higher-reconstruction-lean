import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! The 4752 composition read with a genuinely changing first
object label, as in each finite-to-original vertical. As before,
the comparison uses the *given* homogeneous map equality and
identity components in the same target H⁰ category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (cls exacts onH onH_cls)
universe u v a b c
variable {k : Type u} [Field k] {S : Type a} {T : Type b} {U : Type c}
variable {L : Table.{u,v,a} k S} {M : Table.{u,v,b} k T} {N : Table.{u,v,c} k U}
variable {F : S → T} {G : T → U}

def strictHZeroCompLabelled31 (f : Table.StrictConeFunctor31 L M F)
    (g : Table.StrictConeFunctor31 M N G) (h : Table.StrictConeFunctor31 L N (G ∘ F))
    (read : ∀ A B n x, (g.map (F A) (F B)).app n ((f.map A B).app n x) = (h.map A B).app n x) :
    strictConeFunctorHZero31 f ⋙ strictConeFunctorHZero31 g ≅ strictConeFunctorHZero31 h :=
  NatIso.ofComponents (fun A => Iso.refl (⟨G (F A.val)⟩ : Table.OriginalHZeroObj31 N)) (by
    intro A B z
    let P := strictConeFunctorHZero31 f ⋙ strictConeFunctorHZero31 g
    let Q := strictConeFunctorHZero31 h
    have hm : P.map z = Q.map z := by
      obtain ⟨x,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective z
      change onH (g.map (F A.val) (F B.val)) 0 (onH (f.map A.val B.val) 0
        (cls (L.hom A.val B.val) 0 x)) = onH (h.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x)
      simp only [onH_cls]
      exact congrArg (cls (N.hom (G (F A.val)) (G (F B.val))) 0) (Subtype.ext (read A.val B.val 0 x.val))
    have hr : P.map z ≫ 𝟙 (P.obj B) = P.map z := CategoryTheory.Category.comp_id _
    have hl : 𝟙 (Q.obj A) ≫ Q.map z = Q.map z := CategoryTheory.Category.id_comp _
    exact hr.trans (hm.trans hl.symm))

#print axioms strictHZeroCompLabelled31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
