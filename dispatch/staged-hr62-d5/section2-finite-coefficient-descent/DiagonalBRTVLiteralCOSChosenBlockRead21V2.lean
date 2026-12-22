import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDecode21

/-! The decoded singleton is the actual existing first arrow in each
leg of the same P, before any native envelope or quasi unit is supplied. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap BarNormalizedDefect
open HHPrimitive.Anchor
open ContactDescent.Small
open FiniteTw
open FormalDiagonalHessian DiagonalMixed
variable {k A O : Type} [Field k] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {C : Category.{0,0,1} k} {objects : O → C.Obj}
  {m : Ops k (Sigma J)}

section Koszul
variable {I : Type} [Fintype I] [DecidableEq I]

theorem koszulChosenSingletonBlock21 (S : SideData k I false J)
    (V : S.FullValid m) (hm : Minimal (susp J) m) (j : J 0)
    (e : UnitRows (⟨0,j⟩ : Sigma J) S.out) (n : ℤ) (i : J n) :
    singletonBlockValue21 (koszul S) (left_dg S V hm j e) n i =
      (fullFirst S V hm).app n (atom (k:=k) n i) := by
  apply (koszul S).inj n
  calc
    _ = Bridge.terms V.morphism [⟨n,i⟩] := put_singletonBlockValue21 _ _ _ _
    _ = unary (Bridge.terms V.morphism) (atom (k:=k) n i).val :=
      (unary_single (Bridge.terms V.morphism) ⟨n,i⟩).symm
    _ = _ := (read_full S V hm n (atom (k:=k) n i)).symm

end Koszul

section Ambient
variable {H : Incidence A O} {g : A → ℤ} {unit : O → A} {a : Ops k A}
  {W : Objectwise H g unit a} {U : UniversalFamily g unit a W C objects}
  {D : Grid C objects} {t : O}

omit [∀ n, Fintype (J n)] in
theorem ambientChosenSingletonBlock21 (F : Whole D U)
    (P : AnchoredArrow k A (Sigma J) H t) (V : P.Valid g (susp J))
    (same : P.base = a) (j : J 0)
    (st : Strict (⟨0,j⟩ : Sigma J) (W.corner_unit t) P.arrow)
    (n : ℤ) (i : J n) :
    singletonBlockValue21 (ambient D t) (right_dg F P V same st) n i =
      ((U.r t t).comp (cornerFirst P g V)).app n (atom (k:=k) n i) := by
  apply (ambient D t).inj n
  calc
    _ = staged F P [⟨n,i⟩] := put_singletonBlockValue21 _ _ _ _
    _ = unary (staged F P) (atom (k:=k) n i).val :=
      (unary_single (staged F P) ⟨n,i⟩).symm
    _ = _ := (read_staged F P V n (atom (k:=k) n i)).symm

end Ambient

#print axioms koszulChosenSingletonBlock21
#print axioms ambientChosenSingletonBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
