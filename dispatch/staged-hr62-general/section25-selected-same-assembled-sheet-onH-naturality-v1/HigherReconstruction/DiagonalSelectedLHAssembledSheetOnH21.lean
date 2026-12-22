import HigherReconstruction.KQAssembled

/-! The homogeneous representative square for the actual assembled
arrow, before it is known to be a quasi-isomorphism. In particular
this uses Sheet.arrow.onH, not Sheet.edge or COS.Edge.equiv. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalDGA DiagonalClasses HHPrimitive HHBarMap.DGSide
universe u
variable {k : Type u} [Field k]
    {A B : DiagonalDGA.Algebra.{u,u} k} {P : COS.AlgebraDG k}

theorem sheet_arrow_onH_cls21 (s : Sheet A P) (n : ℤ)
    (a : cycles A.c n) (b : At.cycles P.W P.d n) (e : s.a n a.val = b.val) :
    s.arrow.onH n (grade A n (cls A.c n a)) = Periodic.cls P n b := by
  have h : s.arrow.cycles n (onCycle A n a) = b := by
    apply Subtype.ext
    change s.morph (put A n a.val) = b.val
    exact (s.on_put a.val).trans e
  rw [grade_class A n a, s.arrow.onH_mk]
  exact congrArg (Periodic.cls P n) h

theorem indexed_arrow_onH_natural21 (f : Morphism (RingHom.id k) A B) (n : ℤ)
    (a : DiagonalClasses.H A.c n) :
    (ofIndexed f).arrow.onH n (grade A n a) =
      grade B n (DiagonalClasses.onH (onChain f) n a) := by
  obtain ⟨a,rfl⟩ := (exacts A.c n).mkQ_surjective a
  rw [DiagonalClasses.onH_cls, grade_class B n (onCycles (onChain f) n a)]
  exact sheet_arrow_onH_cls21 (ofIndexed f) n a (onCycle B n (onCycles (onChain f) n a)) rfl

#print axioms sheet_arrow_onH_cls21
#print axioms indexed_arrow_onH_natural21
end HigherReconstruction.PointRecovery.Morita.Assemble
end
