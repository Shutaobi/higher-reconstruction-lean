import HigherReconstruction.D5GeoDiskAR
import HigherReconstruction.D5GeoCornerCenter

/-!
The complete product comparison for the marked disk isomorphisms, at
the corner stage. The generic centre, regular row and odd generator
arguments enter separately here; they are not hidden in the duality.
-/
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

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

attribute [local instance] fibre

def second (c : K) : Quot c := vtx (ideal K) (Weyl.diskArc c) 1

theorem second_square (c : K) : second c * second c = second c := by
  unfold second
  rw [vtx_mul,if_pos rfl]

variable [CharZero K]

theorem second_preserved (c d : K) : (compare c d).iso (second c) = second d :=
  (compare c d).marked 1

variable {c d : K} {W W' : Type u} [Ring W] [Ring W'] [Algebra K W] [Algebra K W']
  {X : Fold K (Quot c) W} {Y : Fold K (Quot d) W'}

theorem products (p : EvenChange X Y (compare c d).iso)
    (squares : ∀ x : K, ∃ y, y^2=x)
    [Module.Finite (Base K) (Quot d)]
    (central : ∀ (r : Base K) (v : W'), Y.i (algebraMap (Base K) (Quot d) r)*v =
       v*Y.i (algebraMap (Base K) (Quot d) r))
    (row : Odd.Row K (second d)) (simple : GenericallyScalar K (second d))
    {w : W} (u : OddUnit X (second c) w) (g : X.B ≤ X.sandwiches w)
    {w' : W'} (u' : OddUnit Y (second d) w') :
    ∃ F : W ≃ₐ[K] W', (∀ r, F (X.i r) = Y.i ((compare c d).iso r)) ∧
      (∀ z, F z ∈ Y.B ↔ z ∈ X.B) ∧
      ∃ s : (Quot d)ˣ, (∀ v : W', Y.i s * v = v * Y.i s) ∧
        ∀ b ∈ X.B, F b = Y.i s * p.ψ b := by
  have he := second_preserved c d
  have k : OddUnit Y ((compare c d).iso (second c)) w' := he.symm ▸ u'
  exact p.folded u g k (he.symm ▸ row.root_condition (separated d) simple squares Y central)

theorem folded_from_dualities [Module.Finite (Base K) (Quot c)]
    [Module.Finite (Base K) (Quot d)]
    {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
    (f : ResidueDual.Chart.Duality (build (separated c)) C X.actions)
    (g : ResidueDual.Chart.Duality (build (separated d)) D Y.actions)
    (squares : ∀ x : K, ∃ y, y^2=x)
    (central : ∀ (r : Base K) (v : W'), Y.i (algebraMap (Base K) (Quot d) r)*v =
       v*Y.i (algebraMap (Base K) (Quot d) r))
    (row : Odd.Row K (second d)) (simple : GenericallyScalar K (second d))
    {w : W} (u : OddUnit X (second c) w) (gen : X.B ≤ X.sandwiches w)
    {w' : W'} (u' : OddUnit Y (second d) w') :
    ∃ F : W ≃ₐ[K] W', (∀ r, F (X.i r) = Y.i ((compare c d).iso r)) ∧
      (∀ z, F z ∈ Y.B ↔ z ∈ X.B) ∧
      ∃ s : (Quot d)ˣ, (∀ v : W', Y.i s * v = v * Y.i s) ∧
        ∀ b ∈ X.B, F b = Y.i s * (from_dualities f g).ψ b :=
  products (from_dualities f g) squares central row simple u gen u'

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
