import HigherReconstruction.HHCOSTauAlgebra

/-!
# The dg algebra τ≤0 D and its natural map into D

The restricted grading is an internal direct sum; its positive terms
are zero. All signed products and differentials are inherited literally.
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


namespace AlgebraDG
variable (X : AlgebraDG k)

def tauW (i : ℤ) : Submodule k X.sub :=
  (X.piece i).comap X.sub.val.toLinearMap

def tauD : X.sub →ₗ[k] X.sub where
  toFun x := ⟨X.d x.val,X.space_d x.property⟩
  map_add' x y := Subtype.ext (map_add X.d x.val y.val)
  map_smul' a x := Subtype.ext (map_smul X.d a x.val)

theorem tau_spans : (⨆ i, X.tauW i) = ⊤ := by
  have h : X.space ≤ (⨆ i, X.tauW i).map X.sub.val.toLinearMap := by
    apply iSup_le
    intro i x hx
    let y : X.sub := ⟨x,X.piece_le i hx⟩
    exact ⟨y,(le_iSup X.tauW i) (show y ∈ X.tauW i from hx),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := h (show x.val ∈ X.space from x.property)
  have e' : y = x := Subtype.ext e
  exact e' ▸ hy

theorem tau_internal : DirectSum.IsInternal X.tauW := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_,X.tau_spans⟩
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  have h : (⨆ j, ⨆ (_ : j ≠ i), X.tauW j) ≤
      (LinearMap.ker (X.projection i)).comap X.sub.val.toLinearMap := by
    apply iSup_le
    intro j
    apply iSup_le
    intro ne y hy
    exact X.miss ne (X.piece_mem.mp (show y.val ∈ X.piece j from hy)).1
  apply Subtype.ext
  exact (X.hit (X.piece_mem.mp (show x.val ∈ X.piece i from hx)).1).symm.trans (h hx')

def tau : AlgebraDG k where
  T := X.sub
  W := X.tauW
  d := X.tauD
  valid := {
    grading := X.tau_internal
    unit := X.piece_unit
    product := fun {i j x y} hx hy =>
      X.piece_mul (i:=i) (j:=j) (x:=x.val) (y:=y.val) hx hy
    shift := fun {i x} hx => X.piece_d (i:=i) (x:=x.val) hx
    square := fun x => Subtype.ext (X.valid.square x.val)
    leibniz := fun {i x} hx y => Subtype.ext
      (X.valid.leibniz (X.piece_mem.mp (show x.val ∈ X.piece i from hx)).1 y.val) }

def incl : StrictDG X.tau.W X.tau.d X.W X.d where
  alg := X.sub.val
  grade := fun {i x} hx => (X.piece_mem.mp (show x.val ∈ X.piece i from hx)).1
  chain _ := rfl

def Nonpositive : Prop := ∀ i : ℤ, 0 < i → X.W i = ⊥

theorem tau_nonpositive : X.tau.Nonpositive := by
  intro i hi
  apply bot_unique
  intro x hx
  exact Subtype.ext ((X.piece_mem.mp (show x.val ∈ X.piece i from hx)).2.2 hi)

theorem tau_top {x : X.T} : x ∈ X.piece 0 ↔ x ∈ At.cycles X.W X.d 0 := by
  rw [piece,if_neg (lt_irrefl _),if_pos rfl]
  rfl

theorem tau_neg {i : ℤ} (hi : i < 0) : X.piece i = X.W i := by
  rw [piece,if_pos hi,inf_top_eq]

end AlgebraDG

end HigherReconstruction.HHPrimitive.COS
