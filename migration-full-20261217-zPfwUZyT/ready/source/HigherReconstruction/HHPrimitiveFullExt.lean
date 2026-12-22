import HigherReconstruction.HHPrimitiveLimit
import HigherReconstruction.HHCellCanonical

/-!
# §4: full-model extension implies simultaneous linear dg Ext comparison

Use exactly the bar map in the extension. Its inverse acts by pulling
back cochains, prior to taking cohomology. Transport to *arbitrarily
chosen* K-projective resolutions via (4.2). This direction requires
no Noetherian or dimension hypotheses, and gives all integer degrees.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


theorem pulls_cancel (u : Transition M N) (v : Transition N M)
    (inv : (expand v.f).comp (expand u.f) = LinearMap.id) (p : ℤ) :
    Function.LeftInverse (pull (V := X) u.grade u.strict p) (pull v.grade v.strict p) := by
  intro z
  apply Subtype.ext
  change (z.val.comp (expand v.f)).comp (expand u.f) = z.val
  rw [LinearMap.comp_assoc,inv,LinearMap.comp_id]

def pull_iso (D : Actions k R X) (u : Transition M N) (v : Transition N M)
    (inv : (expand v.f).comp (expand u.f) = LinearMap.id)
    (inv' : (expand u.f).comp (expand v.f) = LinearMap.id) (p : ℤ) :
    HH N D p ≃ₗ[k] HH M D p :=
  (u.linearPullback D).comparison (p-1)
    (componentwise_bijective (u.pullback D) (fun r =>
      ⟨(pulls_cancel (X:=X) v u inv' r).injective,(pulls_cancel (X:=X) u v inv r).surjective⟩)
      (p-1))

variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)

def dgExtIso (u : Transition M N) (v : Transition N M)
    (inv : (expand v.f).comp (expand u.f) = LinearMap.id)
    (inv' : (expand u.f).comp (expand v.f) = LinearMap.id)
    (i : Pair k R) (p : ℤ) : pairLinear L' i p ≃ₗ[k] pairLinear L i p :=
  (eq42ExtLinear (L' i.1) (rightAct k R i.2.carrier) t' (Cut.minUnary n) qi' p).symm.trans
    ((pull_iso (pairActions i) u v inv inv' p).trans
      (eq42ExtLinear (L i.1) (rightAct k R i.2.carrier) t (Cut.minUnary m) qi p))

include qi qi' m n in
theorem all_ext_of_extension (x : Frame M N q) (ex : ExtendsPair x) (i : Pair k R) (p : ℤ) :
    Nonempty (pairLinear L' i p ≃ₗ[k] pairLinear L i p) := by
  obtain ⟨u,v,_,_,inv,inv',_,_⟩ := ex
  exact ⟨dgExtIso L L' t t' qi qi' m n u v inv inv' i p⟩

include qi qi' m n in
theorem matrix_of_extension (x : Frame M N q) (ex : ExtendsPair x) (i : Pair k R) :
    Module.finrank k (pairLinear L' i (-q)) = Module.finrank k (pairLinear L i (-q)) :=
  (all_ext_of_extension L L' t t' qi qi' m n x ex i (-q)).some.finrank_eq

#print axioms pull_iso
#print axioms dgExtIso
#print axioms matrix_of_extension
end HigherReconstruction.HHPrimitive

