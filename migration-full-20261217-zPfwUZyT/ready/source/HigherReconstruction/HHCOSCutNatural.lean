import HigherReconstruction.HHCOSCutTracks
import HigherReconstruction.HHCOSSpanClasses

/-!
# Cohomology comparison respects the literal section projection
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (d : ℤ) (hd : 2 ≤ d)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d)))
  (f : Arrow (Cut.model M m (suspendedCutoff d hd)) (Cut.model N n (suspendedCutoff d hd)))


theorem window_proj_mpr {E : Model k B R} {q r : ℤ}
    (w : Window M E r) (e : Window M E q = Window M E r) (hr : q = r) :
    (e.mpr w).proj.f = w.proj.f := by
  subst q
  rfl

theorem input_projection :
    (inputWindow M m d hd).proj.f = Cut.down k M.g (1-d) :=
  window_proj_mpr (q:=2-d-1) (Cut.window M m (suspendedCutoff d hd))
    (by rw [show 2-d-1 = 1-d by omega]) (by omega)

theorem input_word (P : DGSide U₁ Q₁) (x : Words k A) :
    P.windowTaylor t (inputWindow M m d hd) (expand (Cut.down k M.g (1-d)) x) =
      P.projCut (2-d) (P.taylorQ t x) := by
  have e := LinearMap.congr_fun (P.windowTaylor_projection t (inputWindow M m d hd)) x
  rw [LinearMap.comp_apply,input_projection] at e
  exact e

theorem to_window_class (P : DGSide U₁ Q₁) (i : ℤ) (x : Top k M.g i) :
    (P.cutArrow (2-d)).onH (i+1) (classes (taylor P t) m i x) =
      classes (cut_taylor (input_model t qi m d hd P)) (Cut.minimal M m (suspendedCutoff d hd))
        i (topUnary i (Cut.projection M m (suspendedCutoff d hd)).grade x) := by
  rw [classes,LinearMap.comp_apply,StrictDG.onH_mk]
  apply congrArg (At.boundaries (P.truncW (2-d)) (P.truncD (2-d)) (i+1)).mkQ
  apply Subtype.ext
  change P.projCut (2-d) (P.taylorQ t (letter x.val)) =
    P.windowTaylor t (inputWindow M m d hd) (letter (unary (Cut.down k M.g (1-d)) x.val))
  rw [← input_word t m d hd P,HHPrimitive.expand_letter]

theorem top_square (F : Iso φ M N)
    (e : (expand (Cut.down k N.g (1-d))).comp (expand F.f) =
      (expand f.f).comp (expand (Cut.down k M.g (1-d))))
    (i : ℤ) (x : Top k M.g i) :
    topUnary i (Cut.projection N n (suspendedCutoff d hd)).grade (topUnary i F.gr x) =
      topUnary i f.grade (topUnary i (Cut.projection M m (suspendedCutoff d hd)).grade x) := by
  have g := LinearMap.congr_fun e (letter x.val)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,HHPrimitive.expand_letter,
    HHPrimitive.expand_letter,HHPrimitive.expand_letter,HHPrimitive.expand_letter] at g
  apply Subtype.ext
  have v := congrArg corestrict g
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply corestrict letter,
    Model.corestrict_letter_id,LinearMap.id_apply,LinearMap.id_apply] at v
  exact v

end HigherReconstruction.HHPrimitive.COS
