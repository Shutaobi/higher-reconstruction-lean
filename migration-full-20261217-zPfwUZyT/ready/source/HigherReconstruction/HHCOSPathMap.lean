import HigherReconstruction.HHCOSPath

/-!
# Comparison of cohomology transport along directed and reversed edges
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


namespace Zigzag

variable (obj : AlgebraDG k → AlgebraDG k)
  (edge : ∀ {X Y : AlgebraDG k}, Edge X Y → Edge (obj X) (obj Y))

def map : {X Y : AlgebraDG k} → Zigzag X Y → Zigzag (obj X) (obj Y)
  | _, _, .nil X => .nil (obj X)
  | _, _, .fwd p f => (map p).fwd (edge f)
  | _, _, .bwd p f => (map p).bwd (edge f)

variable (i : ℤ) (η : ∀ X, H X i ≃ₗ[k] H (obj X) i)
  (comm : ∀ {X Y : AlgebraDG k} (f : Edge X Y) (x : H X i),
    (edge f).equiv i (η X x) = η Y (f.equiv i x))

include comm in
theorem map_natural (p : Zigzag X Y) (x : H X i) :
    (p.map obj edge).equiv i (η X x) = η Y (p.equiv i x) := by
  induction p with
  | nil => rw [map,equiv_nil,equiv_nil]; rfl
  | fwd p f ih =>
    rw [map,equiv_fwd,equiv_fwd,LinearEquiv.trans_apply,LinearEquiv.trans_apply,ih,comm]
  | bwd p f ih =>
    rw [map,equiv_bwd,equiv_bwd,LinearEquiv.trans_apply,LinearEquiv.trans_apply,ih]
    apply (edge f).equiv i |>.injective
    rw [LinearEquiv.apply_symm_apply,comm,LinearEquiv.apply_symm_apply]

def concat (p : Zigzag X Y) : {Z : AlgebraDG k} → Zigzag Y Z → Zigzag X Z
  | _, .nil _ => p
  | _, .fwd q f => (concat p q).fwd f
  | _, .bwd q f => (concat p q).bwd f

theorem concat_equiv (p : Zigzag X Y) (q : Zigzag Y Z) :
    (p.concat q).equiv i = (p.equiv i).trans (q.equiv i) := by
  induction q with
  | nil => rw [concat,equiv_nil]; rfl
  | fwd q f ih => rw [concat,equiv_fwd,equiv_fwd,ih]; rfl
  | bwd q f ih => rw [concat,equiv_bwd,equiv_bwd,ih]; rfl

end Zigzag

end HigherReconstruction.HHPrimitive.COS
