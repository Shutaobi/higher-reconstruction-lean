import HigherReconstruction.LASteps

/-! Composition with a local comparison on *the same* marked dg vertex.
The two chosen frames need not coincide, even when the endpoints of
the dg zigzag are the very same algebra. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells
universe u
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4200
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X} {p : Zigzag X.val Y.val}
variable {Q R : Frame X} {U V : Frame Y}

variable {A B : Type u}
theorem inverse_grade (a : A → ℤ) (b : B → ℤ)
    (f : List A → Letters k B) (e : Letters k A ≃ₗ[k] Letters k B)
    (he : unary f = e.toLinearMap)
    (g : ∀ i, (project b i).comp (expand f) = (expand f).comp (project a i)) (i : ℤ) :
    (project a i).comp (expand (backTerms f e he)) =
      (expand (backTerms f e he)).comp (project b i) := by
  rw [back_bar]
  apply LinearMap.ext
  intro y
  let inv := back f e he
  apply inv.injective
  change inv (project a i (inv.symm y)) = inv (inv.symm (project b i y))
  rw [inv.apply_symm_apply]
  have eq := LinearMap.congr_fun (g i) (inv.symm y)
  change project b i (inv (inv.symm y)) = inv (project a i (inv.symm y)) at eq
  rw [inv.apply_symm_apply] at eq
  exact eq.symm

theorem through_empty {C : Type u} (f : List A → Letters k B) (g : List B → Letters k C) :
    through f g [] = 0 := by
  apply extract_empty
  rw [LinearMap.comp_apply,show expand f 1 = 1 from expand_empty f]
  exact expand_empty _

def Typed.adjust {Z : Live k} {M : Frame Z} {q : Zigzag Y.val Z.val} {r : Zigzag X.val Z.val}
    (h : Typed Q U p) (l : Typed U M q)
    (eq : (inFrames Q U p).trans (inFrames U M q) = inFrames Q M r) :
    Typed Q M r := by
  have he : unary (through h.f l.f) = (inFrames Q M r).toLinearMap := by
    rw [Anchor.first,h.first,l.first,← eq]
    rfl
  have g (i : ℤ) : (project M.wt i).comp (expand (through h.f l.f)) =
      (expand (through h.f l.f)).comp (project Q.wt i) := by
    rw [bar,← LinearMap.comp_assoc,l.proj,LinearMap.comp_assoc,h.proj,LinearMap.comp_assoc]
  exact ⟨through h.f l.f, through_empty _ _,Anchor.strict _ _ h.strict l.strict,he,
    Anchor.chain _ _ _ _ _ h.chain l.chain,g,inverse_grade Q.wt M.wt _ _ he g⟩

theorem trivial_frame (A B : Frame X) :
    inFrames A B (.nil X.val) = A.mark.trans B.mark.symm := by
  apply LinearEquiv.ext
  intro x
  apply congrArg B.mark.symm
  apply DFinsupp.ext
  intro n
  change (Zigzag.nil X.val).equiv n (A.mark x n) = A.mark x n
  rw [Zigzag.equiv_nil]
  rfl

def Typed.before (h : Typed R U p) (l : Typed Q R (.nil X.val)) : Typed Q U p :=
  l.adjust h (by
    rw [trivial_frame]
    apply LinearEquiv.ext
    intro x
    simp [inFrames])

def Typed.after (h : Typed Q U p) (l : Typed U V (.nil Y.val)) : Typed Q V p :=
  h.adjust l (by
    rw [trivial_frame]
    apply LinearEquiv.ext
    intro x
    simp [inFrames])

#print axioms inverse_grade
#print axioms through_empty
#print axioms Typed.adjust
#print axioms trivial_frame
#print axioms Typed.before
#print axioms Typed.after
end HigherReconstruction.HHPrimitive.Anchor
end
