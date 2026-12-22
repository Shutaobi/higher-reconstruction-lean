import HigherReconstruction.HHSharpInvisible
import HigherReconstruction.HHRebaseAll

/-!
# Arbitrary H⁰ labels on the Laurent counterexample

Neither the matrix nor the quotient-head test sees the difference,
regardless of which prescribed label is used. A label is an actual
isomorphism of H⁰-algebras; it is not a permutation of the simples.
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
open Rebase

namespace Unique
variable {S B U : Type u} [Ring S] [Algebra k S] [Ring U] [Algebra k U]
  {N : Model k B S} (P' : DGSide N U) (φ : R ≃ₐ[k] S)
  (e : S →ₐ[k] k) (loc : Local e)
  (X Y : Type u) [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X]
  [IsScalarTower k Rᵐᵒᵖ X] [IsSimpleModule Rᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y] [Module Rᵐᵒᵖ Y]
  [IsScalarTower k Rᵐᵒᵖ Y] [IsSimpleModule Rᵐᵒᵖ Y]

def transported (p : ℤ) :
    transportedExt φ P' X Y p ≃ₗ[k] NormalH P' (Cells.scalar e) (Cells.scalar e) p := by
  letI := restriction (AlgEquiv.op φ.symm) X
  letI := restriction (AlgEquiv.op φ.symm) Y
  letI := restrict_tower (AlgEquiv.op φ.symm) X
  letI := restrict_tower (AlgEquiv.op φ.symm) Y
  letI := restrict_simple (AlgEquiv.op φ.symm) X
  letI := restrict_simple (AlgEquiv.op φ.symm) Y
  exact ext P' e loc X Y p

theorem compares (C : Cells P I) (D : Cells P' J)
    (h : Local C.residue) (h' : Local D.residue) (p : ℤ)
    (r : Module.finrank k (C.Ext p) = Module.finrank k (D.Ext p)) :
    Matches φ P P' p := by
  intro W Z _ _ _ _ _ _ _ _ _ _
  exact (ext P C.residue h W Z p).finrank_eq.trans
    (r.trans (transported P' φ D.residue h' W Z p).finrank_eq.symm)

end Unique

namespace Laurent
variable (k) (d : ℤ) (hd : 2 ≤ d) (φ : O k ≃ₐ[k] O k)

theorem every_matrix (p : ℤ) : Matches φ (plain k).side (graded k d hd).side p :=
  Unique.compares (graded k d hd).side φ (plainParam k).cells (param k d hd).cells
    (Unique.power_local k) (Unique.power_local k) p (same_ext k d hd p).finrank_eq

theorem every_head (i : ℤ) (ne : i ≠ 0) :
    heads φ (plain_presents k) (presents k d hd) i := by
  let q := plain_presents k
  let s := presents k d hd
  letI := cohomModule q i
  letI := cohomModule s i
  letI := restriction (env φ) (Head k (O k) (s.Graded i))
  haveI := Rad.zero_head q i (t k) (parameter_radical k)
    (fun _ => ⟨0,(plain_vanish k i ne).elim _ _⟩)
  haveI := Rad.zero_head s i (t k) (parameter_radical k) (t_surj k d hd i ne)
  exact ⟨LinearEquiv.ofBijective
    (0 : Head k (O k) (q.Graded i) →ₗ[Env k (O k)] Head k (O k) (s.Graded i))
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩

theorem every_layer (n : ℕ) :
    ¬ layers φ (plain_presents k) (presents k d hd) (wt d n) := by
  let q := plain_presents k
  let s := presents k d hd
  letI := cohomModule q (wt d n)
  letI := cohomModule s (wt d n)
  letI := restriction (env φ) (s.Graded (wt d n))
  rintro ⟨f⟩
  have z := plain_vanish k _ (wt_ne d hd n)
  have j := (cohomEquiv k d hd n).injective
  exact one_ne_zero (j (f.symm.injective (z.elim _ _)))

theorem every_failure :
    (plain k).Failure (graded k d hd) φ d hd :=
  Grading.failure (plain k) (graded k d hd) φ d hd (plain_z k) (zeroPart k d hd)
    (plain_cut k _ (by omega)) (cut k d hd) (1-d) (plain_other k _ (by omega))
    (layer_nonzero k d hd)

end Laurent

end HigherReconstruction.HHSharp
