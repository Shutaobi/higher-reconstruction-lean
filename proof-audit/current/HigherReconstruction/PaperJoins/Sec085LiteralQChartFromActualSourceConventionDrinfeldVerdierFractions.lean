import HigherReconstruction.PaperJoins.Sec085ActualOldQDegreeZeroChartFromRealQuotientAndLiftedClass
import HigherReconstruction.PaperJoins.Sec085LiteralDrinfeldSameArrowDenAndIntrinsicHZeroLocalization
import HigherReconstruction.DiagonalBRTVConvention
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-! Read the literal Drinfeld quotient's ordinary roof chart from
the same actual degree-zero source class. The source cone convention
identifies each old Den with the represented cone class, including
the very same third object in Intrinsic. Drinfeld 3.4 and the ordinary
Verdier right calculus then supply only its authentic right fractions. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory PointRecovery.Morita
open TableHomLift31
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
open DiagonalClasses (exacts)
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1900000
variable {k : Type u} [Field k] {O : Type (u+1)} {C : Cat.{u} O}
variable [Enriched k C] (A : DG k C)
local notation "S" => liftTable A.chain.table
local notation "Q" => constructedLiteralDrinfeld31 S C.Intrinsic
local notation "L" => Table.drinfeld34LiteralHZeroIngress31 Q
local notation "R" => Table.drinfeld34RepresentedConeFamily31 S C.Intrinsic

def originalSourceHZeroUpRead85 {X Y : O} (a : C.W X Y 0) : (S).Hom X Y 0 :=
  (oldLiftHZeroClass85 A X Y).symm ⟨a.val,a.property⟩

theorem originalSourceHZeroUpRead_comp85 {X Y Z : O}
    (a : C.W X Y 0) (b : C.W Y Z 0) :
    originalSourceHZeroUpRead85 A (zeroCompOf85 C a b) =
      (S).comp (zero_add (0:ℤ)) (originalSourceHZeroUpRead85 A b) (originalSourceHZeroUpRead85 A a) := by
  apply (oldLiftHZeroClass85 A X Z).injective
  apply Subtype.ext
  rw [oldLiftHZeroClass_comp85]
  change ((oldLiftHZeroClass85 A X Z) ((oldLiftHZeroClass85 A X Z).symm
      ⟨(zeroCompOf85 C a b).val,(zeroCompOf85 C a b).property⟩)).val =
    C.mul
      ((oldLiftHZeroClass85 A X Y) ((oldLiftHZeroClass85 A X Y).symm ⟨a.val,a.property⟩)).val
      ((oldLiftHZeroClass85 A Y Z) ((oldLiftHZeroClass85 A Y Z).symm ⟨b.val,b.property⟩)).val
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem originalSourceDenToLiteralConeFamily85 (cc : A.ConeConvention)
    {X Y : O} (a : C.W X Y 0) :
    C.Den C.Intrinsic a.val ↔
      R (show (⟨X⟩ : Table.OriginalHZeroObj31 S) ⟶ ⟨Y⟩ from originalSourceHZeroUpRead85 A a) := by
  let x := (A.zeroClass X Y).symm (⟨a.val,a.property⟩ : C.space k X Y 0)
  have hx : (A.zeroClass X Y x).val = a.val :=
    congrArg Subtype.val ((A.zeroClass X Y).apply_symm_apply _)
  have hread : originalSourceHZeroUpRead85 A a = liftHZeroEquiv31 A.chain.table X Y x := rfl
  change C.Den C.Intrinsic a.val ↔
    ∃ Z : O, (S).ConeOverClass31 (originalSourceHZeroUpRead85 A a) Z ∧ C.Intrinsic Z
  rw [hread]
  constructor
  · rintro ⟨Z,b,c,t,hZ⟩
    obtain ⟨f,hf⟩ := (exacts (A.chain.table.hom X Y) 0).mkQ_surjective x
    have h0 : Table.degreeZero f = x := hf
    have hval : (A.gradeClass X Y 0 (Table.degreeZero f)).val = a.val := by
      rw [h0]
      exact hx
    have ht : C.Triangle (A.gradeClass X Y 0 (Table.degreeZero f)).val b c :=
      hval.symm ▸ t
    obtain ⟨p,hpf,hp⟩ := (cc X Y Z f).mp ⟨b,c,ht⟩
    have hcone : A.chain.table.ConeOverClass31 x Z :=
      ⟨p,(congrArg Table.degreeZero hpf).trans h0,hp⟩
    exact ⟨Z,(actualHomUpDownPreserveEachRepresentedCone85 A.chain.table x Z).mpr hcone,hZ⟩
  · rintro ⟨Z,hcone,hZ⟩
    obtain ⟨p,hp,hr⟩ := (actualHomUpDownPreserveEachRepresentedCone85 A.chain.table x Z).mp hcone
    obtain ⟨b,c,t⟩ := (cc X Y Z p.f).mpr ⟨p,rfl,hr⟩
    have hval : (A.gradeClass X Y 0 (Table.degreeZero p.f)).val = a.val := by
      rw [hp]
      exact hx
    exact ⟨Z,b,c,hval ▸ t,hZ⟩

/-- The genuine fixed literal quotient chart. The right calculus
is on this exact represented-cone denominator class, not an
assertion about an arbitrary old W. -/
def literalDrinfeldHZeroRoofChart85
    (cc : A.ConeConvention) (pre : A.chain.table.Pretriangulated)
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cf : (R).HasRightCalculusOfFractions) :
    OriginalHZeroRoofChart85 C (fun X => (⟨X⟩ : Table.OriginalHZeroObj31 (Q).dg)) := by
  letI : (L).IsLocalization R := actualLiteralBoothQHZeroLocalizationForIntrinsic85 A pre dr
  letI : (R).HasRightCalculusOfFractions := cf
  refine {
    read := fun {X Y} a => (L).map (originalSourceHZeroUpRead85 A a)
    comp := ?_
    invert := ?_
    represent := ?_ }
  · intro X Y Z a b
    have h := originalSourceHZeroUpRead_comp85 A a b
    change (L).map (originalSourceHZeroUpRead85 A (zeroCompOf85 C a b)) =
      (L).map (originalSourceHZeroUpRead85 A a) ≫ (L).map (originalSourceHZeroUpRead85 A b)
    rw [h]
    exact (L).map_comp _ _
  · intro X Y s hs
    exact Localization.inverts L R _ ((originalSourceDenToLiteralConeFamily85 A cc s).mp hs)
  · intro X Y a
    obtain ⟨φ,hφ⟩ := Localization.exists_rightFraction L R a
    let Z := φ.X'.val
    let s₀ := oldLiftHZeroClass85 A Z X φ.s
    let b₀ := oldLiftHZeroClass85 A Z Y φ.f
    let s : C.W Z X 0 := ⟨s₀.val,s₀.property⟩
    let b : C.W Z Y 0 := ⟨b₀.val,b₀.property⟩
    have hs : originalSourceHZeroUpRead85 A s = φ.s :=
      (oldLiftHZeroClass85 A Z X).symm_apply_apply φ.s
    have hb : originalSourceHZeroUpRead85 A b = φ.f :=
      (oldLiftHZeroClass85 A Z Y).symm_apply_apply φ.f
    have hsR : C.Den C.Intrinsic s.val := (originalSourceDenToLiteralConeFamily85 A cc s).mpr
      (show R (originalSourceHZeroUpRead85 A s) from by rw [hs]; exact φ.hs)
    refine ⟨Z,s,b,hsR,?_⟩
    change (L).map (originalSourceHZeroUpRead85 A s) ≫ a =
      (L).map (originalSourceHZeroUpRead85 A b)
    rw [hs,hb,hφ]
    exact φ.map_s_comp_map L (Localization.inverts L R)

#print axioms originalSourceDenToLiteralConeFamily85
#print axioms literalDrinfeldHZeroRoofChart85
end HigherReconstruction.Periodic.Cat.DG
end
