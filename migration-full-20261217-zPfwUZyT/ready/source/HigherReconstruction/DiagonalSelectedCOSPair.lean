import HigherReconstruction.DiagonalSelectedCOSConvention
import HigherReconstruction.DiagonalSelectedIndexedRoofContact
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalDGA PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt FormalDiagonalHessian DiagonalMixed
open BarTriangular BarVariation BarCoderivation HHBarMap Characteristic.Unfold
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6900
variable {k A O I : Type} [Field k] [Fintype I] [DecidableEq I]
  {J : ℤ → Type} [∀ n, Fintype (J n)] {H : Incidence A O} {e t : O} {N : ℕ}

/-- The view of the chosen T as one retained diagonal arrow. No chosen
Taylor coefficient, inverse, operation, or tag is changed. -/
def ChosenGenerator.diagonalAnchor (R : ChosenGenerator k A (Sigma J) N H t) :
    AnchoredArrow k A (Sigma J) H t :=
  ⟨R.base,R.source,R.arrow,R.inverse⟩

omit [∀ n, Fintype (J n)] in
theorem ChosenGenerator.diagonalAnchor_valid
    (R : ChosenGenerator k A (Sigma J) N H t) (L : Layout O N)
    (forgetShift : O → O) (g : A → ℤ) (vr : R.Valid L forgetShift e g (susp J)) :
    R.diagonalAnchor.Valid g (susp J) :=
  ⟨vr.minimal,vr.curved_zero,vr.target_grade,vr.target_square,
    vr.arrow_zero,vr.arrow_grade,vr.chain,vr.inverse⟩

omit [∀ n, Fintype (J n)] in
theorem ChosenGenerator.diagonalAnchor_change {K : Type} [Field K]
    (R : ChosenGenerator k A (Sigma J) N H t) (f : k →+* K) :
    (R.change f).diagonalAnchor = R.diagonalAnchor.change f := rfl

section
variable (g : A → ℤ) (u : O → A) (m : Ops k A) (W : Objectwise H g u m)
  (C : Category.{0,0,1} k) (objects : O → C.Obj)

/-- The one actual mixed-hom family rho_A¹, before any one-object
restriction or Yoneda transport. The internal labels of Hom(x,y) are
matrix row/column, so the categorical Hom is objects y→objects x. -/
structure UniversalFamily where
  r : ∀ x y : O, Chain (zeroCode k (g ∘ (Subtype.val : HomLabel H x y → A)))
    (C.dg.hom (objects y) (objects x))
  quasi : ∀ x y, Quasi (r x y)
  strict_mark : ∀ x : O,
    (r x x).app 0 (unitCell (g ∘ (Subtype.val : HomLabel H x x → A))
      (W.corner_unit x) (W.corner_unit_degree x)) = C.dg.id (objects x)

end

section
variable (P : AnchoredArrow k A (Sigma J) H t) (g : A → ℤ)
  (v : P.Valid g (susp J)) (S : SideData k I false J) (q : S.FullValid P.source)
  (C : Category.{0,0,1} k) (objects : O → C.Obj)
  (rho : Chain (zeroCode k (g ∘ (Subtype.val : HomLabel H t t → A)))
    (C.dg.hom (objects t) (objects t)))

/-- A single source E or E' compared with two targets, to the full
Koszul end and the common enveloping category. The component of the
whole object's universal unit is fixed outside the record, so the
two separate legs cannot choose distinct copies of U(common table). -/
structure FixedUniversalLeg where
  Q : DiagonalDGA.Algebra k
  eta : Chain (zeroCode k (susp J)) Q.c
  eta_quasi : Quasi eta
  left : Morphism (RingHom.id k) Q (HExt.model S.b false)
  right : Morphism (RingHom.id k) Q (C.dg.atLabel (objects t))
  leftSquare : left.f.comp eta = fullFirst S q v.minimal
  rightSquare : right.f.comp eta = rho.comp (cornerFirst P g v)

namespace FixedUniversalLeg
variable (V : FixedUniversalLeg P g v S q C objects rho)

def atUniversal (h : Quasi rho) : AtUniversalUnit P g v S q C objects :=
  ⟨V.Q,V.eta,rho,V.eta_quasi,h,V.left,V.right,V.leftSquare,V.rightSquare⟩
end FixedUniversalLeg
end


section
variable (P : AnchoredArrow k A (Sigma J) H t) (g : A → ℤ)
  (v : P.Valid g (susp J)) (S : SideData k I false J) (q : S.FullValid P.source)
  (C M : Category.{0,0,1} k) (objects : O → C.Obj) (Y : C.dg.Embedding M.dg)
  (unit : O → A) (W : Objectwise H g unit P.base)
  (F : UniversalFamily g unit P.base W C objects)
  (L : FixedUniversalLeg P g v S q C objects (F.r t t))

namespace FixedUniversalLeg
/-- Both paths at one object retain the very unit of the common family.
Can be instantiated at E and T independently; no compatibility of their
strictifications on different one-object algebras is asserted. -/
theorem shared_family_unit (j : J 0) (hu : UnitRows (⟨0,j⟩ : Sigma J) S.out)
    (marker : HomLabel H t t) (hm : marker.val = unit t)
    (strict : Strict (⟨0,j⟩ : Sigma J) marker P.arrow) :
    L.left.f.app 0 (L.eta.app 0 (unitCell (susp J) ⟨0,j⟩ rfl)) = (HExt.model S.b false).u ∧
    (AtUniversalUnit.intoPerfect P g v S q C M objects
      (FixedUniversalLeg.atUniversal P g v S q C objects (F.r t t) L (F.quasi t t)) Y).f.app 0
      (L.eta.app 0 (unitCell (susp J) ⟨0,j⟩ rfl)) = M.dg.id (Y.obj (objects t)) := by
  have eq : marker = W.corner_unit t := Subtype.ext hm
  subst marker
  exact AtUniversalUnit.both_unit P g v S q C M objects
    (FixedUniversalLeg.atUniversal P g v S q C objects (F.r t t) L (F.quasi t t)) Y
    j hu (W.corner_unit t) (W.corner_unit_degree t) strict (F.strict_mark t)

end FixedUniversalLeg
end

#print axioms FixedUniversalLeg.shared_family_unit

#print axioms ChosenGenerator.diagonalAnchor_valid
#print axioms ChosenGenerator.diagonalAnchor_change
#print axioms FixedUniversalLeg.atUniversal
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
