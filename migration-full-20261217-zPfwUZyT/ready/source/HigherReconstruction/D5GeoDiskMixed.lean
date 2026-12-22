import HigherReconstruction.D5GeoFoldMap
import HigherReconstruction.D5GeoTimeCube

/-! §8.3: the specified ordinary isomorphism, not an unspecified one,
identifies all mixed products via dual principal parts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual
attribute [local instance] Ordered.scalars

theorem tower (c : K) : IsScalarTower K (Base K) (Quot c) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

attribute [local instance] tower
variable [CharZero K]

theorem fixes (c d : K) : Odd.Cube.Fixes (compare c d).iso := compare_cube c d

def generic (c d : K) : Localized K (Quot c) ≃ₐ[K] Localized K (Quot d) :=
  Odd.Cube.generic (fixes c d)

theorem extends_lattice (c d : K) (a : Quot c) :
    generic c d (lattice (k:=K) a) = lattice (k:=K) ((compare c d).iso a) :=
  Odd.Cube.generic_lattice (fixes c d) a

def bar (c d : K) : Principal K (Quot c) ≃ₗ[K] Principal K (Quot d) :=
  Odd.Cube.bar (fixes c d)

theorem quotient_agrees (c d : K) (a : Localized K (Quot c)) :
    bar c d (ResidueDual.principal (k:=K) a) = ResidueDual.principal (k:=K) (generic c d a) :=
  Odd.Cube.descend_apply (fixes c d) a

variable {c d : K} {W W' : Type u} [Ring W] [Ring W'] [Algebra K W] [Algebra K W']
  {X : Fold K (Quot c) W} {Y : Fold K (Quot d) W'}
  (p : Odd.Dual X) (q : Odd.Dual Y)

def mixed : EvenChange X Y (compare c d).iso := p.even q (fixes c d)

theorem mixed_formula (b : X.B) (z : Principal K (Quot d)) :
    q.pair ⟨(mixed p q).ψ b, ((mixed p q).odd b).mpr b.property⟩ z =
      p.pair b ((bar c d).symm z) := by
  have hb : (⟨(mixed p q).ψ b, ((mixed p q).odd b).mpr b.property⟩ : Y.B) =
      p.compare q (fixes c d) b := Subtype.ext (p.even_odd q (fixes c d) b)
  rw [hb]
  exact p.compare_apply q (fixes c d) b z

theorem mixed_mark (j : V) :
    (mixed p q).ψ (X.i (vtx (ideal K) (Weyl.diskArc c) j)) =
      Y.i (vtx (ideal K) (Weyl.diskArc d) j) := by
  rw [EvenChange.marked,(compare c d).marked]

theorem mixed_multiplication (a a' : Quot c) (b : W) :
    (mixed p q).ψ (X.i a * b * X.i a') =
      Y.i ((compare c d).iso a) * (mixed p q).ψ b * Y.i ((compare c d).iso a') :=
  p.mixed q (fixes c d) a a' b

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
