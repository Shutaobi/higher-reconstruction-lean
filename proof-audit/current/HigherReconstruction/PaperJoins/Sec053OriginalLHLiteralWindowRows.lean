import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHTransfer
import HigherReconstruction.PeifferFullBoth

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
universe u
variable {k : Type u} [Field k]

private theorem weightKept53 (X : COS.AlgebraDG k) (hn : X.Nonpositive) (i : ℤ) :
    X.W i ≤ X.piece i := by
  intro x hx
  refine X.piece_mem.mpr ⟨hx, ?_, ?_⟩
  · intro e
    subst i
    have dx : X.d x ∈ X.W 1 := by simpa only [zero_add] using X.valid.shift hx
    rwa [hn 1 (by decide), Submodule.mem_bot] at dx
  · intro hi
    rwa [hn i hi, Submodule.mem_bot] at hx

private theorem inTau53 (X : COS.AlgebraDG k) (hn : X.Nonpositive) (x : X.T) : x ∈ X.sub := by
  have spans : (⨆ i, X.W i) = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp X.valid.grading).2
  have all : (⊤ : Submodule k X.T) ≤ X.space := by
    rw [← spans]
    exact iSup_le fun i => (weightKept53 X hn i).trans (X.piece_le i)
  exact all (show x ∈ (⊤ : Submodule k X.T) from Submodule.mem_top)

private def intoTau53 (X : COS.AlgebraDG k) (hn : X.Nonpositive) :
    StrictDG X.W X.d X.tau.W X.tau.d where
  alg := (AlgHom.id k X.T).codRestrict X.sub (inTau53 X hn)
  grade := fun {i _x} hx => weightKept53 X hn i hx
  chain := fun _ => Subtype.ext rfl

/-- For the original nonpositive algebra the projection starts on Q itself,
not merely on its connective subalgebra. Its ring map is the actual quotient. -/
def originalFullWindowProjection53 {Λ : Type u} [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) :
    StrictDG (full W).W (full W).d (window W).W (window W).d :=
  (intoTau53 (full W) (full_nonpositive W)).thenMap ((full W).neg.projection (-1))

theorem originalFullWindowProjection_onH53 {Λ : Type u} [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) (i : ℤ) (lo : -1 ≤ i) (hi : i ≤ 0) (x : COS.H (full W) i) :
    (originalFullWindowProjection53 W).onH i x = (full W).windowEquiv lo hi x := by
  let X := full W
  let b := intoTau53 X (full_nonpositive W)
  have cancel : b.thenMap X.incl = StrictDG.ident X.W X.d := StrictDG.ext (fun _ => rfl)
  have eq : b.onH i x = (X.inclEquiv i hi).symm x := by
    apply (X.inclEquiv i hi).injective
    rw [LinearEquiv.apply_symm_apply]
    change X.incl.onH i (b.onH i x) = x
    rw [← StrictDG.thenMap_H, cancel, StrictDG.ident_H]
  change (b.thenMap (X.neg.projection (-1))).onH i x = X.windowEquiv lo hi x
  rw [StrictDG.thenMap_H, COS.AlgebraDG.windowEquiv_eq, eq]
  rfl

section Rows
variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0]

/-- Postcomposition uses the identity-valued strict presentation map, followed
by the literal quotient on the very same ring, not an inverse zigzag. -/
private def toOriginalWindow53 :
    StrictDG (presentation W).weight (presentation W).dQ (window W).W (window W).d :=
  ((basis W).strict (augmentation W)).thenMap (originalFullWindowProjection53 W)

variable (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

def originalWindowRows53 : Words k F.frame.I →ₗ[k] (window W).T :=
  (toOriginalWindow53 W).alg.toLinearMap.comp
    ((presentation W).taylorQ (originalPeifferTransition51 W F))

theorem originalWindowRows_word53 (w : List F.frame.I) (ne : w ≠ []) :
    originalWindowRows53 W F (word w) =
      (originalFullWindowProjection53 W).alg ((basis W).ev (F.up.f w)) := by
  exact congrArg (toOriginalWindow53 W).alg
    ((presentation W).taylorQ_word (originalPeifferTransition51 W F) w ne)

theorem originalWindowRows_taylor53 :
    COS.Taylor (originalPeifferMinimal51 W F) (window W).W (window W).d
      (originalWindowRows53 W F) := by
  let g := toOriginalWindow53 W
  let p := (presentation W).taylorQ (originalPeifferTransition51 W F)
  have t := COS.taylor (presentation W) (originalPeifferTransition51 W F)
  change COS.Taylor _ _ _ (g.alg.toLinearMap.comp p)
  refine ⟨?_, fun w => g.grade (t.grade w), ?_, ?_, ?_⟩
  · exact (congrArg g.alg t.empty).trans (map_zero _)
  · exact (congrArg g.alg t.unit).trans (map_one _)
  · intro w hw length
    exact (congrArg g.alg (t.strict w hw length)).trans (map_zero _)
  · have chain : g.alg.toLinearMap.comp (presentation W).dQ =
        (window W).d.comp g.alg.toLinearMap := LinearMap.ext g.chain
    have h : p.comp (originalPeifferMinimal51 W F).b =
        -((presentation W).dQ.comp p) + quadratic (originalPeifferMinimal51 W F).g p := t.chain
    rw [LinearMap.comp_assoc,h,LinearMap.comp_add,LinearMap.comp_neg,
      quadratic_map,← LinearMap.comp_assoc,chain,LinearMap.comp_assoc]

end Rows
#print axioms originalFullWindowProjection_onH53
#print axioms originalWindowRows_word53
#print axioms originalWindowRows_taylor53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress