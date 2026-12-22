import HigherReconstruction.DiagonalBRTVActualKoszulReductionRel31

/-! The actual ε/F quotient cochain, its canonical projection, its
degreewise F-annihilation, and ordinary functoriality over P.
No weak equivalence is claimed for an arbitrary unit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

abbrev nativeKoszulReductionTerm31 (A : KoszulBounded31 F) (i : ℤ) :=
  A.base.cochain.X i ⧸ nativeKoszulReductionRel31 A i

def nativeKoszulReductionP31 (A : KoszulBounded31 F) : Cochain.{u,u} (P k I) where
  X := nativeKoszulReductionTerm31 A
  d i := (nativeKoszulReductionRel31 A i).mapQ (nativeKoszulReductionRel31 A (i+1))
    (A.base.cochain.d i) (fun _ hx => nativeKoszulReductionRel_d31 A i hx)
  dd i z := by
    obtain ⟨x,rfl⟩ := (nativeKoszulReductionRel31 A i).mkQ_surjective z
    change (nativeKoszulReductionRel31 A (i+1+1)).mkQ (A.base.cochain.d (i+1) (A.base.cochain.d i x)) = 0
    rw [A.base.cochain.dd,map_zero]

def nativeKoszulReductionProjectionP31 (A : KoszulBounded31 F) :
    Chain A.base.cochain (nativeKoszulReductionP31 A) :=
  ⟨fun i => (nativeKoszulReductionRel31 A i).mkQ,fun _ _ => rfl⟩

theorem nativeKoszulReductionProjectionP_surj31 (A : KoszulBounded31 F) (i : ℤ) :
    Function.Surjective ((nativeKoszulReductionProjectionP31 A).app i) :=
  (nativeKoszulReductionRel31 A i).mkQ_surjective

theorem nativeKoszulReductionP_Fzero31 (A : KoszulBounded31 F) (i : ℤ)
    (x : nativeKoszulReductionTerm31 A i) : F • x = 0 := by
  obtain ⟨z,rfl⟩ := (nativeKoszulReductionRel31 A i).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A i)).2 (nativeKoszulReductionRel_F31 A i z)

theorem nativeKoszulReductionP_hzero31 (A : KoszulBounded31 F) (i : ℤ)
    (x : A.base.cochain.X i) :
    (nativeKoszulReductionProjectionP31 A).app (target i (-1)) (A.action.h i x) = 0 :=
  (Submodule.Quotient.mk_eq_zero (nativeKoszulReductionRel31 A (target i (-1)))).2
    (nativeKoszulReductionRel_h31 A i x)

def nativeKoszulReductionBoundedP31 (A : KoszulBounded31 F) : BoundedCoh (P k I) where
  cochain := nativeKoszulReductionP31 A
  finiteTerm i := by
    letI := A.base.finiteTerm i
    exact Module.Finite.of_surjective ((nativeKoszulReductionProjectionP31 A).app i)
      (nativeKoszulReductionProjectionP_surj31 A i)
  lower := A.base.lower
  upper := A.base.upper
  outside i h := by
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := nativeKoszulReductionProjectionP_surj31 A i x
    obtain ⟨y,rfl⟩ := nativeKoszulReductionProjectionP_surj31 A i y
    exact congrArg ((nativeKoszulReductionProjectionP31 A).app i) (@Subsingleton.elim _ (A.base.outside i h) x y)

def nativeKoszulReductionMapP31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    Chain (nativeKoszulReductionP31 A) (nativeKoszulReductionP31 B) where
  app i := (nativeKoszulReductionRel31 A i).mapQ (nativeKoszulReductionRel31 B i) (f.val.app i)
    (fun _ hx => nativeKoszulReductionRel_map31 f i hx)
  comm i q := by
    obtain ⟨x,rfl⟩ := nativeKoszulReductionProjectionP_surj31 A i q
    change (nativeKoszulReductionRel31 B (i+1)).mkQ (B.base.cochain.d i (f.val.app i x)) =
      (nativeKoszulReductionRel31 B (i+1)).mkQ (f.val.app (i+1) (A.base.cochain.d i x))
    exact congrArg _ (f.val.comm i x)

#print axioms nativeKoszulReductionP31
#print axioms nativeKoszulReductionP_Fzero31
#print axioms nativeKoszulReductionP_hzero31
#print axioms nativeKoszulReductionBoundedP31
#print axioms nativeKoszulReductionMapP31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
