import HigherReconstruction.DiagonalSelectedCOSUnits
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.Unfold Characteristic.K Characteristic.K.HExt
open Characteristic.K.HExt.KoszulModel FormalDiagonalHessian DiagonalMixed
open BarTriangular BarVariation BarCoderivation HHBarMap
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {k A O I : Type} [Field k] [Fintype I] [DecidableEq I]
  {J : ℤ → Type} [∀ n, Fintype (J n)] {H : Incidence A O} {t : O}

section
variable {D E F : Cochain k}

theorem quasi_chain_comp (f : Chain D E) (g : Chain E F) (hf : Quasi f) (hg : Quasi g) :
    Quasi (g.comp f) := by
  apply Table.quasi_of_bij
  intro n
  rw [chainHom_comp]
  exact (onH_bij g hg n).comp (onH_bij f hf n)

theorem chain_comp_assoc {W : Cochain k} (f : Chain D E) (g : Chain E F)
    (h : Chain F W) : (h.comp g).comp f = h.comp (g.comp f) := rfl
end

section
variable (P : AnchoredArrow k A (Sigma J) H t) (g : A → ℤ)
  (v : P.Valid g (susp J)) (S : SideData k I false J) (w : S.FullValid P.source)
  (C M : PointRecovery.Morita.Category.{0,0,1} k) (objects : O → C.Obj)

/-- Data supplied by the universal strictly unital COS adjunction, before
extending to perfect objects. The marked target object is the image of
the same label t under the unit on the whole objectwise category.
The naturality formula is checked on the actual unary restriction of the
outer map. No comparison of the perfect hulls is an input here. -/
structure AtUniversalUnit where
  Q : DiagonalDGA.Algebra k
  oneUnit : Chain (zeroCode k (susp J)) Q.c
  wholeUnit : Chain (zeroCode k (g ∘ (Subtype.val : HomLabel H t t → A)))
    (C.dg.hom (objects t) (objects t))
  oneQuasi : Quasi oneUnit
  wholeQuasi : Quasi wholeUnit
  left : Morphism (RingHom.id k) Q (HExt.model S.b false)
  right : Morphism (RingHom.id k) Q (C.dg.atLabel (objects t))
  leftSquare : left.f.comp oneUnit = fullFirst S w v.minimal
  rightSquare : right.f.comp oneUnit = wholeUnit.comp (cornerFirst P g v)

namespace AtUniversalUnit
variable (U : AtUniversalUnit P g v S w C objects) (Y : C.dg.Embedding M.dg)

local notation "dObj" => objects t

/-- The strict dg map on the target End is the image under the actual
Yoneda/perfect embedding of the chosen universal arrow; its unit is
not reselected after reaching the perfect category. -/
def intoPerfect :
    Morphism (RingHom.id k) U.Q (M.dg.atLabel (Y.obj dObj)) where
  f := (Y.arrow.f dObj dObj).comp U.right.f
  one := by
    change (Y.arrow.f dObj dObj).app 0 (U.right.f.app 0 U.Q.u) = M.dg.id (Y.obj dObj)
    rw [U.right.one]
    exact Y.arrow.one _
  mul {a b n} e x y := by
    change (Y.arrow.f dObj dObj).app n (U.right.f.app n (U.Q.m e x y)) =
      M.dg.m e ((Y.arrow.f dObj dObj).app a (U.right.f.app a x))
      ((Y.arrow.f dObj dObj).app b (U.right.f.app b y))
    rw [U.right.mul]
    exact Y.arrow.mul e _ _

def toRectified :
    RectifiedOne P g v S w M (Y.obj dObj) where
  Q := U.Q
  u := U.oneUnit
  v := (Y.arrow.f dObj dObj).comp U.wholeUnit
  u_quasi := U.oneQuasi
  v_quasi := quasi_chain_comp _ _ U.wholeQuasi (Y.arrow.quasi _ _)
  koszul := U.left
  marked := intoPerfect P g v S w C M objects U Y
  koszul_unit := U.leftSquare
  marked_unit := by
    change (((Y.arrow.f dObj dObj).comp U.right.f).comp U.oneUnit) =
      ((Y.arrow.f dObj dObj).comp U.wholeUnit).comp (cornerFirst P g v)
    rw [chain_comp_assoc,U.rightSquare,chain_comp_assoc]

/-- Both literal end arrows evaluate a *single* original degree-zero
unit via the same source unit chain, and the images are genuine dg
identities (not merely cohomology classes). -/
theorem both_unit (j : J 0) (h : UnitRows (⟨0,j⟩ : Sigma J) S.out)
    (a : HomLabel H t t) (da : g a.val = -1)
    (b : Strict (⟨0,j⟩ : Sigma J) a P.arrow)
    (wholeMark : U.wholeUnit.app 0 (unitCell (g ∘ (Subtype.val : HomLabel H t t → A)) a da) =
      C.dg.id dObj) :
    U.left.f.app 0 (U.oneUnit.app 0 (unitCell (susp J) ⟨0,j⟩ rfl)) = (HExt.model S.b false).u ∧
    (intoPerfect P g v S w C M objects U Y).f.app 0 (U.oneUnit.app 0 (unitCell (susp J) ⟨0,j⟩ rfl)) =
      M.dg.id (Y.obj dObj) := by
  let u := unitCell (k:=k) (susp J) (⟨0,j⟩ : Sigma J) rfl
  refine ⟨?_,?_⟩
  · have hh := congrArg (fun F : Chain (zeroCode k (susp J)) (HExt.model S.b false).c => F.app 0 u)
      U.leftSquare
    exact hh.trans (fullFirst_unit S w v.minimal j h)
  · let V := toRectified P g v S w C M objects U Y
    have hh := congrArg (fun F : Chain (zeroCode k (susp J)) (M.dg.hom (Y.obj dObj) (Y.obj dObj)) =>
        F.app 0 u) V.marked_unit
    refine hh.trans ?_
    change (Y.arrow.f dObj dObj).app 0
      (U.wholeUnit.app 0 ((cornerFirst P g v).app 0 u)) = M.dg.id (Y.obj dObj)
    rw [cornerFirst_unit P g v _ a rfl da b,wholeMark]
    exact Y.arrow.one _

#print axioms intoPerfect
#print axioms toRectified
#print axioms both_unit
end AtUniversalUnit
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
