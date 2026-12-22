import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31
import HigherReconstruction.DiagonalEnhancementAction

/-! Match witnesses of a Hom-lifted table are lowered on the same
labels, conjugating the two original H-zero composites by the genuine
cohomology equivalence. No new object match is supplied. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalClasses (cycles cls exacts)
universe u v w
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)

theorem liftHGradeEquiv_comp31 {a b c : O} {p q n : ℤ} (e : p+q=n)
    (x : T.Hom b c p) (y : T.Hom a b q) :
    liftHGradeEquiv31 (T.hom a c) n (T.comp e x y) =
      (liftTable T).comp e (liftHGradeEquiv31 (T.hom b c) p x)
        (liftHGradeEquiv31 (T.hom a b) q y) := by
  obtain ⟨x,rfl⟩ := (exacts (T.hom b c) p).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (T.hom a b) q).mkQ_surjective y
  change liftHGradeEquiv31 (T.hom a c) n
      (T.comp e (cls (T.hom b c) p x) (cls (T.hom a b) q y)) =
    (liftTable T).comp e
      (liftHGradeEquiv31 (T.hom b c) p (cls (T.hom b c) p x))
      (liftHGradeEquiv31 (T.hom a b) q (cls (T.hom a b) q y))
  have hc : upCycleGrade31 (T.hom a c) n (T.zcomp e x y) =
      (liftTable T).zcomp e (upCycleGrade31 (T.hom b c) p x)
        (upCycleGrade31 (T.hom a b) q y) := by
    apply Subtype.ext
    rfl
  let x' : (liftTable T).ZMap b c p := upCycleGrade31 (T.hom b c) p x
  let y' : (liftTable T).ZMap a b q := upCycleGrade31 (T.hom a b) q y
  calc
    _ = liftHGradeEquiv31 (T.hom a c) n (cls (T.hom a c) n (T.zcomp e x y)) :=
      congrArg (liftHGradeEquiv31 (T.hom a c) n) (Table.comp_cls T e x y)
    _ = cls ((liftTable T).hom a c) n (upCycleGrade31 (T.hom a c) n (T.zcomp e x y)) :=
      liftHGradeEquiv31_cls (T.hom a c) n _
    _ = cls ((liftTable T).hom a c) n ((liftTable T).zcomp e x' y') :=
      congrArg (cls ((liftTable T).hom a c) n) hc
    _ = _ := (Table.comp_cls (liftTable T) e x' y').symm

theorem liftHGradeEquiv_ident31 (a : O) :
    liftHGradeEquiv31 (T.hom a a) 0 (T.ident a) = (liftTable T).ident a := rfl

def downMatch31 {a b : O} (m : (liftTable T).Match a b) : T.Match a b where
  f := downCycleGrade31 (T.hom a b) 0 m.f
  g := downCycleGrade31 (T.hom b a) 0 m.g
  gf := by
    apply (liftHGradeEquiv31 (T.hom a a) 0).injective
    rw [liftHGradeEquiv_comp31, liftHGradeEquiv_ident31]
    exact m.gf
  fg := by
    apply (liftHGradeEquiv31 (T.hom b b) 0).injective
    rw [liftHGradeEquiv_comp31, liftHGradeEquiv_ident31]
    exact m.fg

#print axioms liftHGradeEquiv_comp31
#print axioms liftHGradeEquiv_ident31
#print axioms downMatch31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
