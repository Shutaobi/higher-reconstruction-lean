import HigherReconstruction.HHSharpTransport
import HigherReconstruction.HHSharpSimple

/-!
# The failure without degreewise finiteness, with φ = H⁰ of the actual input

This uses the same Extension, Matches, heads and layers predicates as the
criterion. All labels occur, and even allowing all matrices and all
negative heads misses this failure.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHSemi HigherReconstruction.HHPrimitive
open Rebase DGSide

namespace Grading

variable {S T : Type u} [Ring S] [Algebra k S] [Ring T] [Algebra k T]
  (D : Grading k Q R) (E : Grading k T S) (φ : R ≃ₐ[k] S)
  (d : ℤ) (hd : 2 ≤ d) (z : D.ZeroPart) (w : E.ZeroPart)

def labelOf (f : Arrow (D.stage d hd) (E.stage d hd)) (iso : Function.Bijective (unary f.f)) :=
  stagePhi D.minimal E.minimal (suspendedCutoff d hd) f (D.coordinates z) (E.coordinates w) iso

theorem liftLabel (u : D.Concentrated (2-d)) (v : E.Concentrated (2-d)) :
    ∃ f : Arrow (D.stage d hd) (E.stage d hd), f.f [] = 0 ∧
    ∃ iso : Function.Bijective (unary f.f), D.labelOf E d hd z w f iso = φ := by
  let p := path φ u v
  obtain ⟨a,ha⟩ := COS.representative D.same E.same D.same_quasi E.same_quasi
    D.minimal E.minimal d hd p
  have h := (COS.representative_label φ D.same E.same D.same_quasi E.same_quasi
    D.minimal E.minimal d hd (D.coordinates z) (E.coordinates w) p a ha).mp
      (label φ u v (dgCutoff d hd))
  exact ⟨a,ha.1,ha.2.1,stagePhi_unique φ D.minimal E.minimal (suspendedCutoff d hd)
    (D.coordinates z) (E.coordinates w) a ha.2.1 h⟩

end Grading

namespace Laurent
variable (k) (d : ℤ) (hd : 2 ≤ d)

theorem failure_at (φ : O k ≃ₐ[k] O k) :
    ∃ a : Arrow ((plain k).stage d hd) ((graded k d hd).stage d hd),
      a.f [] = 0 ∧ ∃ iso : Function.Bijective (unary a.f),
      let ψ := (plain k).labelOf (graded k d hd) d hd (plain_z k) (zeroPart k d hd) a iso
      ψ = φ ∧
      (∀ p, Matches ψ (plain k).side (graded k d hd).side p) ∧
      (∀ i, i < 0 → heads ψ (plain_presents k) (presents k d hd) i) ∧
      ¬ layers ψ (plain_presents k) (presents k d hd) (1-d) ∧
      ¬ Extension ψ (plain k).minimal (graded k d hd).minimal (suspendedCutoff d hd) a := by
  obtain ⟨a,z,iso,h⟩ := Grading.liftLabel (plain k) (graded k d hd) φ d hd
    (plain_z k) (zeroPart k d hd) (plain_cut k _ (by omega)) (cut k d hd)
  refine ⟨a,z,iso,h,?_,?_,?_,?_⟩
  · exact every_matrix k d hd _
  · exact fun i hi => every_head k d hd _ i hi.ne
  · rw [← wt_zero d]
    exact every_layer k d hd _ 0
  · exact (every_failure k d hd _).2.2 a

attribute [local instance] local_ring

theorem sharp :
    Central k (O k) ∧
    Intrinsic.Above (plain k).side d ∧ Intrinsic.Above (graded k d hd).side d ∧
    (plain k).Concentrated (2-d) ∧ (graded k d hd).Concentrated (2-d) ∧
    ¬ Module.Finite (O k) ((presents k d hd).Graded (1-d)) ∧
    ¬ Nonempty (COS.Zigzag (COS.side (plain k).side) (COS.side (graded k d hd).side)) ∧
    ∀ φ : O k ≃ₐ[k] O k,
      (plain k).Failure (graded k d hd) φ d hd ∧
      (∀ p, Matches φ (plain k).side (graded k d hd).side p) ∧
      (∀ i, i ≠ 0 → heads φ (plain_presents k) (presents k d hd) i) ∧
      ∀ n, ¬ layers φ (plain_presents k) (presents k d hd) (wt d n) := by
  obtain ⟨u,v,a,b,_,_,_,f,n⟩ := counterexample k d hd
  exact ⟨central k,a,b,u,v,f,n,fun φ => ⟨every_failure k d hd φ,every_matrix k d hd φ,
    every_head k d hd φ,every_layer k d hd φ⟩⟩

end Laurent

end HigherReconstruction.HHSharp
