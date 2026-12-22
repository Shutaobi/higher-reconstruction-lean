import HigherReconstruction.HHSharpUnique
import HigherReconstruction.HHPrimitiveAllExt

/-!
# From the one residue comparison to the actual quantifiers of §4

The two chosen k-linear identifications of S and T need not agree.
Conjugation intertwines both actions on Hom, hence gives equivalences
of normalized cochain complexes and of the normal-bar Ext groups.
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

namespace Unique
open HigherReconstruction.HHPrimitive

variable (e : R →ₐ[k] k) (loc : Local e)
variable (S T : Type u) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
  [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
  [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
  [IsScalarTower k Rᵐᵒᵖ T] [IsSimpleModule Rᵐᵒᵖ T]

def conjugate : (S →ₗ[k] T) ≃ₗ[k] (k →ₗ[k] k) :=
  (scalarIso e loc S).arrowCongr (scalarIso e loc T)

abbrev actual (k R S T : Type u) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T] :=
  homActions (rightAct k R S) (rightAct k R T)

abbrev scalarPair := homActions (Cells.scalar e) (Cells.scalar e)

theorem left (r : R) (f : S →ₗ[k] T) :
    conjugate e loc S T ((actual k R S T).left r f) =
      (scalarPair e).left r (conjugate e loc S T f) := by
  apply LinearMap.ext
  intro x
  let a := scalarIso e loc S
  let b := scalarIso e loc T
  change b (f ((rightAct k R S).act r (a.symm x))) = b (f (a.symm (e r * x)))
  rw [act e loc S,← smul_eq_mul,map_smul a.symm]

theorem right (r : R) (f : S →ₗ[k] T) :
    conjugate e loc S T ((actual k R S T).right r f) =
      (scalarPair e).right r (conjugate e loc S T f) := by
  apply LinearMap.ext
  intro x
  let a := scalarIso e loc S
  let b := scalarIso e loc T
  change b ((rightAct k R T).act r (f (a.symm x))) = e r * b (f (a.symm x))
  rw [act e loc T,map_smul,smul_eq_mul]

variable (M)

def chain : (linearBar M (actual k R S T)).Hom (linearBar M (scalarPair e)) where
  app p :=
    { toFun := post M.g M.u p (conjugate e loc S T).toLinearMap
      map_add' := (post M.g M.u p (conjugate e loc S T).toLinearMap).map_add
      map_smul' := fun c x => Subtype.ext (LinearMap.ext fun z =>
        (conjugate e loc S T).map_smul c (x.val z)) }
  comm _ x := Subtype.ext (AsHom.delta_intertwine M _ _
    (conjugate e loc S T).toLinearMap (left e loc S T) (right e loc S T) x.val)

def compareHH (p : ℤ) : HH M (actual k R S T) p ≃ₗ[k] HH M (scalarPair e) p :=
  (chain M e loc S T).comparison (p-1)
    (componentwise_bijective (chain M e loc S T).forget (fun n =>
      ⟨post_injective M.g M.u n _ (conjugate e loc S T).injective,
       post_surjective M.g M.u n _ (conjugate e loc S T).surjective⟩) (p-1))

variable {M} (P)

def ext (p : ℤ) :
    Intrinsic.Ext P S T p ≃ₗ[k] NormalH P (Cells.scalar e) (Cells.scalar e) p :=
  let a := (linearEvalH (rightAct k R S) (rightAct k R T) M p).trans
    (barToNormal P _ _ p)
  let b := (linearEvalH (Cells.scalar e) (Cells.scalar e) M p).trans (barToNormal P _ _ p)
  a.symm.trans ((compareHH M e loc S T p).trans b)

include loc in
theorem above (d : ℤ) (h : ∀ p, d < p → Subsingleton (NormalH P (Cells.scalar e) (Cells.scalar e) p)) :
    Intrinsic.Above P d := by
  intro U V _ _ _ _ _ _ _ _ _ _ p hp
  exact ⟨fun x y => (ext P e loc U V p).injective ((h p hp).elim _ _)⟩

variable {B Q' : Type u} [Ring Q'] [Algebra k Q'] {N : Model k B R} (P' : DGSide N Q')

include loc in
theorem matrix (d : ℤ)
    (h : Module.finrank k (NormalH P (Cells.scalar e) (Cells.scalar e) d) =
      Module.finrank k (NormalH P' (Cells.scalar e) (Cells.scalar e) d)) :
    Intrinsic.Matrix P P' d := by
  intro U V _ _ _ _ _ _ _ _ _ _
  exact (ext P e loc U V d).finrank_eq.trans (h.trans (ext P' e loc U V d).finrank_eq.symm)

end Unique

end HigherReconstruction.HHSharp
