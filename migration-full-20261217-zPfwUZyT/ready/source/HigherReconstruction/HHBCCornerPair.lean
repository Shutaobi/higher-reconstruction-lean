import HigherReconstruction.HHBCCornerStrict
/-! A single pair of transfer arrays and its two restrictions; the
source table and target table are not changed at the corner. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k A B O : Type u} [Field k]
variable (H : Incidence A O) (J : Incidence B O)
  (g : A → ℤ) (h : B → ℤ) (m : Ops k A) (n : Ops k B)

/-- The specified arrays are the two maps of the same transfer. No assertion
of existence, quasi-inverses, or recovery of the arrays from cohomology. -/
structure Pair where
  up : List A → Letters k B
  down : List B → Letters k A
  upChain : CoalChain g h m n up
  downChain : CoalChain h g n m down
  uA : ∀ t : O, End H t
  uB : ∀ t : O, End J t
  upStrict : ∀ t, Strict (uA t).val (uB t).val up
  downStrict : ∀ t, Strict (uB t).val (uA t).val down
  closedA : ∀ t, Closed H H t m
  closedB : ∀ t, Closed J J t n
  closedUp : ∀ t, Closed H J t up
  closedDown : ∀ t, Closed J H t down

namespace Pair
variable {H J g h m n} (D : Pair H J g h m n) (t : O)

def restrict : Pair (k:=k)
    ({source := fun _ : End H t => ULift.up (), target := fun _ => ULift.up ()} : Incidence (End H t) (ULift.{u} Unit))
    ({source := fun _ : End J t => ULift.up (), target := fun _ => ULift.up ()} : Incidence (End J t) (ULift.{u} Unit))
    (g ∘ Subtype.val) (h ∘ Subtype.val) (atObject H t m) (atObject J t n) where
  up := rows H J t D.up
  down := rows J H t D.down
  upChain := chain H J t g m (D.closedA t) h n (D.closedB t) D.up
    (D.closedUp t) D.upChain
  downChain := chain J H t h n (D.closedB t) g m (D.closedA t) D.down
    (D.closedDown t) D.downChain
  uA _ := ⟨D.uA t,⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  uB _ := ⟨D.uB t,⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  upStrict _ := strict H J t D.up (D.closedUp t) _ _ (D.upStrict t)
  downStrict _ := strict J H t D.down (D.closedDown t) _ _ (D.downStrict t)
  closedA _ _ _ _ := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  closedB _ _ _ _ := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  closedUp _ _ _ _ := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  closedDown _ _ _ _ := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩

theorem same_up (w : List (End H t)) :
    letters J t ((D.restrict t).up w) = D.up (w.map Subtype.val) :=
  read H J t D.up (D.closedUp t) w

theorem same_down (w : List (End J t)) :
    letters H t ((D.restrict t).down w) = D.down (w.map Subtype.val) :=
  read J H t D.down (D.closedDown t) w

#print axioms restrict
#print axioms same_up
#print axioms same_down
end Pair
end HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
end
