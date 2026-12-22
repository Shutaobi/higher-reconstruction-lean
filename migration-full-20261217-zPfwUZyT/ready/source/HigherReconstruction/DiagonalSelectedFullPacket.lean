import HigherReconstruction.DiagonalSelectedBothAnchors
import HigherReconstruction.DiagonalSelectedShiftMarks
import HigherReconstruction.DiagonalSelectedFullKoszul
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation Characteristic.Unfold HHBarMap
open scoped Classical
universe u v w z z' q
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w}
  {I : Type z} {J : Type z'} {O : Type q} {N : ℕ}
variable [Fintype I] [Fintype J] {F₀ : ℤ → Type} {F₁ : ℤ → Type}
  [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

/-- Original base equation, split columns, minimal-source Taylor map,
and explicit degreewise cohomology inverse for both stabilized objects
descend in the exact same packet as the chosen T, embedding and shift
marks. No coefficient field is selected separately for either side. -/
theorem descend_full_stabilizations [Countable A] {H : Incidence A O} {t e : O}
    {ε ε' : Bool}
    (R : ChosenGenerator k A (Sigma F₁) N H t)
    (P : AnchoredArrow k A (Sigma F₀) H e)
    (S₀ : SideData k I ε F₀) (S₁ : SideData k J ε' F₁)
    (L : Layout O N) (forgetShift : O → O) (g : A → ℤ)
    (same : P.base = R.base) (whole : Minimal g R.base)
    (r : R.Valid L forgetShift e g (susp F₁)) (p : P.Valid g (susp F₀))
    (s₀ : S₀.FullValid P.source) (s₁ : S₁.FullValid R.source)
    (W : Fin 4 × Fin N → ShiftMark k A)
    (sx sy : Fin 4 × Fin N → Bool)
    (shiftLaw : ∀ a : Fin 4 × Fin N, (W a).Valid H g
      (forgetShift (L.atSlot a.1 a.2)) (L.atSlot a.1 a.2)
      (L.shift (L.atSlot a.1 a.2)) (sx a) (sy a) R.base)
    (preField : Subfield k) (hpre : Countable preField)
    (embedding : Universal k h) :
    ∃ k₀ : Subfield k, Countable k₀ ∧ preField ≤ k₀ ∧ ∃ (ι : k₀ →+* h)
      (R₀ : ChosenGenerator k₀ A (Sigma F₁) N H t)
      (P₀ : AnchoredArrow k₀ A (Sigma F₀) H e)
      (T₀ : SideData k₀ I ε F₀) (T₁ : SideData k₀ J ε' F₁)
      (W₀ : Fin 4 × Fin N → ShiftMark k₀ A),
      R₀.change k₀.subtype = R ∧ P₀.change k₀.subtype = P ∧
      T₀.change k₀.subtype = S₀ ∧ T₁.change k₀.subtype = S₁ ∧
      (∀ a, (W₀ a).change k₀.subtype = W a) ∧
      (P₀.change ι).base = (R₀.change ι).base ∧ Minimal g (R₀.change ι).base ∧
      (R₀.change ι).Valid L forgetShift e g (susp F₁) ∧
      (P₀.change ι).Valid g (susp F₀) ∧
      (T₀.change ι).FullValid (P₀.change ι).source ∧
      (T₁.change ι).FullValid (R₀.change ι).source ∧
      (∀ a : Fin 4 × Fin N, ((W₀ a).change ι).Valid H g
        (forgetShift (L.atSlot a.1 a.2)) (L.atSlot a.1 a.2)
        (L.shift (L.atSlot a.1 a.2)) (sx a) (sy a) (R₀.change ι).base) := by
  have cpre : Cover (fun L : Subfield k => preField ≤ L) := by
    letI := hpre
    exact ⟨(preField : Set k),Set.countable_coe_iff.mp hpre,fun _ h => h⟩
  obtain ⟨k₀,h₀,hpre₀,⟨R₀,hR⟩,⟨P₀,hP⟩,⟨T₀,hT₀⟩,⟨T₁,hT₁⟩,hW⟩ :=
    (cpre.both (R.cover.both (P.cover.both (S₀.cover.both
      (S₁.cover.both (Cover.all fun a => (W a).cover)))))).get
  choose W₀ hW₀ using hW
  have baseEq : P₀.base = R₀.base := by
    apply ops_inj k₀.subtype
    change (P₀.change k₀.subtype).base = (R₀.change k₀.subtype).base
    rwa [hR,hP]
  obtain ⟨ι⟩ := embedding k₀ h₀
  have r₀ := (R₀.change_valid L forgetShift e g (susp F₁) k₀.subtype).mp (hR.symm ▸ r)
  have p₀ := (P₀.change_valid g (susp F₀) k₀.subtype).mp (hP.symm ▸ p)
  have w₀ : Minimal g R₀.base := (minimal_iff k₀.subtype ..).mp
    (show Minimal g (R₀.change k₀.subtype).base by rwa [hR])
  refine ⟨k₀,h₀,hpre₀,ι,R₀,P₀,T₀,T₁,W₀,hR,hP,hT₀,hT₁,hW₀,
    congrArg (ops ι) baseEq,(minimal_iff ι ..).mpr w₀,(R₀.change_valid L forgetShift e g (susp F₁) ι).mpr r₀,
    (P₀.change_valid g (susp F₀) ι).mpr p₀,(T₀.fullValid_iff P₀.source ι).mpr ?_,(T₁.fullValid_iff R₀.source ι).mpr ?_,?_⟩
  · apply (T₀.fullValid_iff P₀.source k₀.subtype).mp
    change (T₀.change k₀.subtype).FullValid (P₀.change k₀.subtype).source
    rwa [hP,hT₀]
  · apply (T₁.fullValid_iff R₀.source k₀.subtype).mp
    change (T₁.change k₀.subtype).FullValid (R₀.change k₀.subtype).source
    rwa [hR,hT₁]
  · intro a
    apply (ShiftMark.change_valid (W₀ a) H g _ _ _ _ _ R₀.base ι).mpr
    apply (ShiftMark.change_valid (W₀ a) H g _ _ _ _ _ R₀.base k₀.subtype).mp
    change ((W₀ a).change k₀.subtype).Valid H g _ _ _ _ _ (R₀.change k₀.subtype).base
    rw [hW₀,hR]
    exact shiftLaw a

#print axioms descend_full_stabilizations
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
