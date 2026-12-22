import HigherReconstruction.DiagonalBRTVActualKoszulFiberCover31
import HigherReconstruction.DiagonalBRTVActualKoszulFiberLift31
import HigherReconstruction.DiagonalBRTVActualKoszulFiberHom31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyWhisker31
import HigherReconstruction.DiagonalBRTVActualKoszulStrictPullback31

/-! Actual source cancellation of bounded strict K-quasis modulo
actual negative K homotopy. A difference killed after s factors
through its genuine acyclic fibre. The projection of the next fibre
is an onto quasi denominator and its original first column supplies
the required strict homotopy after precomposition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {X A B : KoszulBounded31 F}

theorem nativeKoszulQuasiPrecancel31 (s : A ⟶ B) (hs : quasi31 F s) (f g : X ⟶ A)
    (h : nativeKoszulHomotopyRel31 F (f ≫ s) (g ≫ s)) :
    ∃ (Y : KoszulBounded31 F) (t : Y ⟶ X), quasi31 F t ∧
      (∀ i, Function.Surjective (t.val.app i)) ∧ nativeKoszulHomotopyRel31 F (t ≫ f) (t ≫ g) := by
  obtain ⟨η,hη,hε⟩ := h
  let a := nativeKoszulSubMap31 f g
  have hd (i : ℤ) (x : X.base.cochain.X i) :
      delta (-1) η i x = s.val.app i (a.val.app i x) := by
    change delta (-1) η i x = s.val.app i (f.val.app i x - g.val.app i x)
    rw [map_sub]
    exact hη i x
  let l := nativeKoszulFiberLift31 s a η hd hε
  let t := nativeKoszulFiberProjection31 l
  let p := nativeKoszulFiberProjection31 s
  have hl : l ≫ p = a := nativeKoszulFiberLift_projection31 s a η hd hε
  have ht : Cover t.val := nativeKoszulFiberProjection_cover31 l (nativeKoszulFiber_acyclic_of_quasi31 s hs)
  refine ⟨nativeKoszulFiber31 l,t,ht.quasi,ht.onto,?_⟩
  obtain ⟨ζ,hζ,hζε⟩ := nativeKoszulHomotopy_compRight31 p (nativeKoszulFiber_projection_null31 l)
  have he : (t ≫ l) ≫ p = t ≫ a :=
    (Category.assoc t l p).trans (congrArg (fun v => t ≫ v) hl)
  refine ⟨ζ,?_,hζε⟩
  intro i x
  have hv := hζ i x
  rw [he] at hv
  change delta (-1) ζ i x =
      (f.val.app i (t.val.app i x) - g.val.app i (t.val.app i x)) -
        p.val.app i (0 : (nativeKoszulFiber31 s).base.cochain.X i) at hv
  simpa only [map_zero,sub_zero] using hv

#print axioms nativeKoszulQuasiPrecancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
