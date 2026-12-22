import HigherReconstruction.DiagonalChosenGeneratorDescent
import HigherReconstruction.DiagonalSelectedAnchor
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation Characteristic.Unfold HHBarMap
open scoped Classical
universe u v w z q b
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {B : Type z}
  {C : Type b} {O : Type q} {N : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000

theorem ops_inj (f : k →+* h) : Function.Injective (ops (A:=A) f) := by
  intro x y H
  funext w
  exact row_inj f (congrFun H w)

section
variable {H : Incidence A O} {t e : O}
variable (R : ChosenGenerator k A B N H t) (A₀ : AnchoredArrow k A C H e)
variable (L : Layout O N) (forgetShift : O → O) (g : A → ℤ) (a : B → ℤ) (b : C → ℤ)

/-- Simultaneously preserve comparison of E and of E′ with the two
corners of the same enhancement. Equality of the descended base tables
is proved by reflection along the chosen inclusion into k, not assumed
because the schemas of the packets happen to agree. -/
theorem descend_two_anchors [Countable A] [Countable B] [Countable C]
    (same : A₀.base = R.base) (r : R.Valid L forgetShift e g a)
    (l : A₀.Valid g b) (embedding : Universal k h) :
    ∃ k₀ : Subfield k, Countable k₀ ∧
      ∃ (R₀ : ChosenGenerator k₀ A B N H t) (P₀ : AnchoredArrow k₀ A C H e) (f : k₀ →+* h),
      R₀.change k₀.subtype = R ∧ P₀.change k₀.subtype = A₀ ∧
      P₀.base = R₀.base ∧ (P₀.change f).base = (R₀.change f).base ∧
      R₀.Valid L forgetShift e g a ∧ P₀.Valid g b ∧
      (R₀.change f).Valid L forgetShift e g a ∧ (P₀.change f).Valid g b ∧
      (∀ n, LevelQuasi a (g ∘ (Subtype.val : HomLabel H t t → A)) (R₀.change f).arrow (R₀.change f).target n) ∧
      (∀ n, LevelQuasi b (g ∘ (Subtype.val : HomLabel H e e → A)) (P₀.change f).arrow (P₀.change f).target n) := by
  obtain ⟨k₀,h₀,⟨R₀,hR⟩,⟨P₀,hP⟩⟩ := (R.cover.both A₀.cover).get
  have rs := (R₀.change_valid L forgetShift e g a k₀.subtype).mp (hR.symm ▸ r)
  have ps := (P₀.change_valid g b k₀.subtype).mp (hP.symm ▸ l)
  have eq : P₀.base = R₀.base := by
    apply ops_inj k₀.subtype
    change (P₀.change k₀.subtype).base = (R₀.change k₀.subtype).base
    rwa [hR,hP]
  obtain ⟨f⟩ := embedding k₀ h₀
  have rr := (R₀.change_valid L forgetShift e g a f).mpr rs
  have ll := (P₀.change_valid g b f).mpr ps
  exact ⟨k₀,h₀,R₀,P₀,f,hR,hP,eq,congrArg (ops f) eq,rs,ps,rr,ll,
    (R₀.change f).coherent L forgetShift e g a rr, (P₀.change f).coherent g b ll⟩

#print axioms ops_inj
#print axioms descend_two_anchors
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
