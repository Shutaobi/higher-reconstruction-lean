import HigherReconstruction.DiagonalSelectedBarArrow
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {O : Type z}
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 110000

/-- Explicit object labels: in the application O is {E,T} with the
formal shifts actually used, not endomorphism bases chosen independently. -/
structure Incidence (A : Type w) (O : Type z) where
  source : A → O
  target : A → O

def HomLabel (H : Incidence A O) (x y : O) :=
  {a : A // H.source a = x ∧ H.target a = y}

instance [Countable A] (H : Incidence A O) (x y : O) : Countable (HomLabel H x y) :=
  inferInstanceAs (Countable {a : A // H.source a = x ∧ H.target a = y})

def restrictRow (H : Incidence A O) (x y : O) (q : Letters k A) :
    Letters k (HomLabel H x y) :=
  Finsupp.subtypeDomain (fun a => H.source a = x ∧ H.target a = y) q

theorem restrictRow_map (H : Incidence A O) (x y : O) (f : k →+* h) (q : Letters k A) :
    rowChange f (HomLabel H x y) (restrictRow H x y q) =
      restrictRow H x y (rowChange f A q) := by
  ext i
  rfl

/-- The T→T operations are read off the *same* full chosen model, and
thus scalar transport does not substitute a newly normalized End(T). -/
def atObject (H : Incidence A O) (x : O) (m : Ops k A) : Ops k (HomLabel H x x) :=
  fun w => restrictRow H x x (m (w.map Subtype.val))

theorem atObject_change (H : Incidence A O) (x : O) (m : Ops k A) (f : k →+* h) :
    (ops f (atObject H x m)) = atObject H x (ops f m) := by
  funext w
  exact restrictRow_map H x x f (m (w.map Subtype.val))

theorem same_read (H : Incidence A O) (x : O) {m : Ops k A}
    (w : List (HomLabel H x x))
    (closed : ∀ a ∈ (m (w.map Subtype.val)).support, H.source a = x ∧ H.target a = x) :
    Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ (atObject H x m w) =
      m (w.map Subtype.val) := by
  ext a
  by_cases ha : H.source a = x ∧ H.target a = x
  · exact Finsupp.embDomain_apply ⟨Subtype.val,Subtype.val_injective⟩ (atObject H x m w) (⟨a,ha⟩ : HomLabel H x x)
  · have e : a ∉ (m (w.map Subtype.val)).support := fun g => ha (closed a g)
    have outside : a ∉ Set.range (Subtype.val : HomLabel H x x → A) := by
      rintro ⟨b,rfl⟩
      exact ha b.property
    rw [Finsupp.embDomain_notin_range _ _ _ outside,Finsupp.notMem_support_iff.mp e]

#print axioms atObject_change
#print axioms same_read
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
