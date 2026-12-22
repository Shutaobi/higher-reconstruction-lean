import HigherReconstruction.HHPeriodDGRoof
import HigherReconstruction.HHPeriodTakahashi

/-!
# A nested full dg subcategory and the corresponding ambient one

The comparison is identity on every raw Hom complex. Essential
surjectivity uses the actual inclusion of the smaller object class; no
claim that thick(M) exhausts the singularity category is needed.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HigherReconstruction.HHBarMap.DGSide
variable {O : Type v} {C : Cat.{u} O}
  {P : O → Prop} {S : Subtype P → Prop} {T : O → Prop}

def flattenObj (e : ∀ X : Subtype P, S X ↔ T X.val) (X : Subtype S) : Subtype T :=
  ⟨X.val.val,(e X.val).mp X.property⟩

def flatten (C : Cat.{u} O) (e : ∀ X : Subtype P, S X ↔ T X.val) :
    Functor ((C.full P).full S) (C.full T) (flattenObj e) where
  map := AddMonoidHom.id _
  grade t := t
  one _ := rfl
  mul _ _ := rfl
  tri t := C.full_triangle t.dist.dist

theorem flatten_equiv (C : Cat.{u} O) (e : ∀ X : Subtype P, S X ↔ T X.val)
    (sub : ∀ X, T X → P X) : (C.flatten e).Equivalence := by
  refine ⟨fun _ _ _ => Function.bijective_id,?_⟩
  intro X
  let Y : Subtype P := ⟨X.val,sub _ X.property⟩
  exact ⟨⟨Y,(e Y).mpr X.property⟩,⟨Iso.refl (C.full T) X⟩⟩

namespace DG
variable {k : Type u} [Field k] [Enriched k C] (B : DG k C)

def flatten (e : ∀ X : Subtype P, S X ↔ T X.val) :
    Strict ((B.full P).full S) (B.full T) (C.flatten e) where
  actual := {
    raw := B.chain.raw.flatten e
    linear _ _ := rfl
    chain _ := rfl }
  square X Y i a := by
    obtain ⟨x,rfl⟩ := (At.boundaries
      (B.chain.raw.space k X.val.val Y.val.val) (B.chain.d X.val.val Y.val.val) i).mkQ_surjective a
    rfl

theorem flatten_quasi (e : ∀ X : Subtype P, S X ↔ T X.val)
    (sub : ∀ X, T X → P X) : (B.flatten e).Quasi :=
  (B.flatten e).quasi_iff.mpr (C.flatten_equiv e sub)

end DG
end Cat

end HigherReconstruction.Periodic
