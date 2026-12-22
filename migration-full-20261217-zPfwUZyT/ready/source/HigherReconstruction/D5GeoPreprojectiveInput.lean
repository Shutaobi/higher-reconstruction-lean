import HigherReconstruction.D5GeoMixedExt
import HigherReconstruction.D5GeoSingleRoot
import HigherReconstruction.D5GeoVertexSpaces
import HigherReconstruction.FRPresent

/-!
The external statements are uniform over the ordinary marked presentations,
not tailored to the generic algebra in the manuscript. CB is only existence
and necessity at a specified dimension vector. CBK is (2.3), with Ext¹
written using off-diagonal derivations. Neither implies by definition that
there is only one simple or that any extension splits.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]

open Moment Moment.Transfer Weyl

structure SimpleRep (F B : Type u) [Field F] [Ring B] [Algebra F B] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [field : Module F carrier]
  [action : Module B carrier]
  [tower : IsScalarTower F B carrier]
  [finite : Module.Finite F carrier]
  [simple : IsSimpleModule B carrier]

attribute [local instance] SimpleRep.add SimpleRep.field SimpleRep.action SimpleRep.tower
  SimpleRep.finite SimpleRep.simple

def pair (d g : Vec ℕ) : ℤ := ∑ i, orthogonal d i * orthogonal g i

theorem pair_sq (d : Vec ℕ) : pair d d=sq d := by
  simp [pair,orthogonal,sq,Fin.sum_univ_succ]
  ring

/-- External: Crawley-Boevey, Geometry of the moment map, Thm 1.2. -/
def CB (F : Type u) [Field F] : Prop :=
  CharZero F → Block.RootCondition F →
  ∀ {B : Type u} [Ring B] [Algebra F B] {b : Vec F} (D : Diagram b B), Presented D →
    ∀ d, criterion b d ↔ ∃ S : SimpleRep F B, vdim D S.carrier=d

/-- External: Crawley-Boevey--Kimura, Prop. 2.6 (formula (2.3)). -/
def CBK (F : Type u) [Field F] : Prop :=
  ∀ {B : Type u} [Ring B] [Algebra F B] {b : Vec F} (D : Diagram b B), Presented D →
  ∀ (S T : Type u) [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
      [Module.Finite F S] [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T]
      [Module.Finite F T],
    (Module.finrank F (ExtST F B S T):ℤ)+pair (vdim D S) (vdim D T) =
      (Module.finrank F (S →ₗ[B] T):ℤ)+Module.finrank F (T →ₗ[B] S)

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
