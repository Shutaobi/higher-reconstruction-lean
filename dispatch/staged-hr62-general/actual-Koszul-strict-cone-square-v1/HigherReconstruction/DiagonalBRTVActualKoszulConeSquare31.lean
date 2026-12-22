import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31

/-! A strict square in the actual finite K category gives the
literal diagonal map of its actual native K cones. The degree +1
shift has its original negative differential and ε-action, so the
same signed h-compatibility is checked on the second slot. The
verified ordinary mapping-cone square criterion supplies quasi. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C D : KoszulBounded31 F}

theorem nativeKoszulShiftOne_map_h31 (p : A ⟶ C) (i : ℤ)
    (x : A.base.cochain.X (i+1)) :
    p.val.app (target i (-1)+1) (A.nativeKoszulShiftH31 1 i x) =
      C.nativeKoszulShiftH31 1 i (p.val.app (i+1) x) := by
  let e : target (i+1) (-1) = target i (-1)+1 := by
    simp only [target_eq]
    omega
  change p.val.app (target i (-1)+1)
      (degreeSign (P k I) 1 • castComponent A.base e (A.action.h (i+1) x)) =
    degreeSign (P k I) 1 • castComponent C.base e (C.action.h (i+1) (p.val.app (i+1) x))
  rw [map_smul,nativeKoszul_chain_app_cast31,p.property]

variable (f : A ⟶ B) (g : C ⟶ D) (p : A ⟶ C) (q : B ⟶ D)

def nativeKoszulConeSquare31 (e : f ≫ q = p ≫ g) :
    nativeKoszulCone31 f ⟶ nativeKoszulCone31 g :=
  ⟨⟨fun i => (q.val.app i).prodMap (p.val.app (i+1)),fun i x => by
    have he : q.val.app (i+1) (f.val.app (i+1) x.2) =
        g.val.app (i+1) (p.val.app (i+1) x.2) :=
      congrArg (fun y : A ⟶ D => y.val.app (i+1) x.2) e
    apply Prod.ext
    · change D.base.cochain.d i (q.val.app i x.1) + g.val.app (i+1) (p.val.app (i+1) x.2) =
        q.val.app (i+1) (B.base.cochain.d i x.1 + f.val.app (i+1) x.2)
      rw [map_add,q.val.comm,he]
    · change -C.base.cochain.d (i+1) (p.val.app (i+1) x.2) =
        p.val.app (i+1+1) (-A.base.cochain.d (i+1) x.2)
      rw [map_neg,p.val.comm]⟩,
    fun i x => by
      change (q.val.app (target i (-1)) (B.action.h i x.1),
          p.val.app (target i (-1)+1) (A.nativeKoszulShiftH31 1 i x.2)) =
        (D.action.h i (q.val.app i x.1),C.nativeKoszulShiftH31 1 i (p.val.app (i+1) x.2))
      exact Prod.ext (q.property i x.1) (nativeKoszulShiftOne_map_h31 p i x.2)⟩

theorem nativeKoszulConeSquare_app31 (e : f ≫ q = p ≫ g) (i : ℤ)
    (x : (nativeKoszulCone31 f).base.cochain.X i) :
    (nativeKoszulConeSquare31 f g p q e).val.app i x =
      (q.val.app i x.1,p.val.app (i+1) x.2) := rfl

theorem nativeKoszulConeSquare_quasi31 (e : f ≫ q = p ≫ g)
    (hp : quasi31 F p) (hq : quasi31 F q) :
    quasi31 F (nativeKoszulConeSquare31 f g p q e) := by
  let U := (show Chain A.base.cochain B.base.cochain from f.val)
  let V := (show Chain C.base.cochain D.base.cochain from g.val)
  let c : Chain (DiagonalTriangle.mappingCone U) (DiagonalTriangle.mappingCone V) :=
    (nativeKoszulConeSquare31 f g p q e).val
  have h₀ (i : ℤ) (x : B.base.cochain.X i) : c.app i (x,0) = (q.val.app i x,0) := by
    change (q.val.app i x,p.val.app (i+1) 0) = (q.val.app i x,0)
    exact Prod.ext rfl (map_zero (p.val.app (i+1)))
  have h₁ (i : ℤ) (x : (DiagonalTriangle.mappingCone U).X i) :
      (c.app i x).2 = p.val.app (i+1) x.2 := rfl
  exact DiagonalEnriched.matrix_quasi p.val q.val c h₀ h₁ hp hq

variable {f g p q}

def nativeKoszulConePrecomp31 (p : A ⟶ C) (g : C ⟶ D) :
    nativeKoszulCone31 (p ≫ g) ⟶ nativeKoszulCone31 g :=
  nativeKoszulConeSquare31 (p ≫ g) g p (𝟙 D) (Category.comp_id _)

theorem nativeKoszulConePrecomp_quasi31 (p : A ⟶ C) (g : C ⟶ D) (hp : quasi31 F p) :
    quasi31 F (nativeKoszulConePrecomp31 p g) := by
  have hi : quasi31 F (𝟙 D) := by
    change Quasi (Chain.id D.base.cochain)
    constructor
    · intro n y hy
      refine ⟨y,hy,0,?_⟩
      change y + D.base.cochain.d n 0 = y
      rw [map_zero,add_zero]
    · intro _ _ _ h
      exact h
  exact nativeKoszulConeSquare_quasi31 (p ≫ g) g p (𝟙 D) (Category.comp_id _) hp hi

#print axioms nativeKoszulShiftOne_map_h31
#print axioms nativeKoszulConeSquare_app31
#print axioms nativeKoszulConeSquare_quasi31
#print axioms nativeKoszulConePrecomp_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
