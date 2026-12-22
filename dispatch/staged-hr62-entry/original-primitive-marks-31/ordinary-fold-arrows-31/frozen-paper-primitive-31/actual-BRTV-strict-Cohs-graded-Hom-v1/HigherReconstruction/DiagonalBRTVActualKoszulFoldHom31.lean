import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! Fold the true arbitrary homogeneous native map on the original
finite-support sum. Regrading changes only an index proof; composition,
scalars and the whole cochain differential are checked on each genuine
degree slot. -/
noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C : KoszulBounded31 F}
set_option maxRecDepth 4700

def foldTotalHom31 {q : ℤ} (f : Homogeneous A.base B.base q) :
    foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B :=
  DirectSum.toModule (P k I) ℤ _ fun i => (foldTotalIn31 B (target i q)).comp (f i)

theorem foldTotalHom_on31 {q : ℤ} (f : Homogeneous A.base B.base q) (i : ℤ) (x : A.base.cochain.X i) :
    foldTotalHom31 f (foldTotalIn31 A i x) = foldTotalIn31 B (target i q) (f i x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 B (target j q)).comp (f j)) i x

theorem foldTotalHom_regrade31 {q r : ℤ} (e : q=r) (f : Homogeneous A.base B.base q) :
    foldTotalHom31 (regrade e f) = foldTotalHom31 f := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalHom31 (regrade e f) (foldTotalIn31 A i x) = foldTotalHom31 f (foldTotalIn31 A i x)
  rw [foldTotalHom_on31,foldTotalHom_on31,regrade_eval]
  exact foldTotalIn_cast31 B (congrArg (target i) e) (f i x)

theorem foldTotalHom_smul31 {q : ℤ} (a : P k I) (f : Homogeneous A.base B.base q) :
    foldTotalHom31 (a • f) = a • foldTotalHom31 f := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalHom31 (a • f) (foldTotalIn31 A i x) =
    a • foldTotalHom31 f (foldTotalIn31 A i x)
  rw [foldTotalHom_on31,foldTotalHom_on31]
  exact map_smul (foldTotalIn31 B (target i q)) a (f i x)

theorem foldTotalHom_comp31 {p q : ℤ} (g : Homogeneous B.base C.base q) (f : Homogeneous A.base B.base p) :
    foldTotalHom31 (compose g f) = (foldTotalHom31 g).comp (foldTotalHom31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalHom31 (compose g f) (foldTotalIn31 A i x) =
    foldTotalHom31 g (foldTotalHom31 f (foldTotalIn31 A i x))
  rw [foldTotalHom_on31,foldTotalHom_on31,foldTotalHom_on31,compose_eval]
  exact foldTotalIn_cast31 C (compDegree i p q) (g (target i p) (f i x))

theorem foldTotalHom_delta31 {q : ℤ} (f : Homogeneous A.base B.base q) :
    foldTotalHom31 (delta q f) =
      (foldTotalD31 B).comp (foldTotalHom31 f) -
        degreeSign (P k I) q • (foldTotalHom31 f).comp (foldTotalD31 A) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalHom31 (delta q f) (foldTotalIn31 A i x) =
    foldTotalD31 B (foldTotalHom31 f (foldTotalIn31 A i x)) -
      degreeSign (P k I) q • foldTotalHom31 f (foldTotalD31 A (foldTotalIn31 A i x))
  rw [foldTotalHom_on31 (delta q f),foldTotalHom_on31 f i x,
    foldTotalD_on31 B,foldTotalD_on31 A,foldTotalHom_on31 f,delta_eval,map_sub,map_smul,
    foldTotalIn_cast31 B,foldTotalIn_cast31 B]

theorem foldTotalHom_h31 :
    foldTotalHom31 A.action.h = foldTotalH31 A := rfl

theorem foldTotalHom_strictZero31 (f : A ⟶ B) :
    foldTotalHom31 (ofChain (A:=A.base) (B:=B.base) f.val).val = foldTotalMap31 f := rfl

#print axioms foldTotalHom_on31
#print axioms foldTotalHom_regrade31
#print axioms foldTotalHom_smul31
#print axioms foldTotalHom_comp31
#print axioms foldTotalHom_delta31
#print axioms foldTotalHom_strictZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
