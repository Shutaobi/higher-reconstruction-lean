import HigherReconstruction.DiagonalBRTVActualKoszulHPullKernel31
import HigherReconstruction.DiagonalBRTVActualKoszulFiberHom31

/-! The source projection of the actual K homotopy pullback is onto,
and its actual kernel is the acyclic fibre of the given quasi s.
The displayed square commutes by the original first-column homotopy,
not by treating an arbitrary acyclic object as contractible. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {X Y Z : KoszulBounded31 F} (f : X ⟶ Z) (s : Y ⟶ Z)

theorem nativeKoszulHPullKernelApp_injective31 (i : ℤ) :
    Function.Injective (nativeKoszulHPullKernelApp31 f s i) := by
  intro x y h
  let a := nativeKoszulFiberSnd31 s i x
  let b := nativeKoszulFiberSnd31 s i y
  have h' : nativeKoszulHPullKernelApp31 f s i (nativeKoszulFiberPair31 s i x.1 a) =
      nativeKoszulHPullKernelApp31 f s i (nativeKoszulFiberPair31 s i y.1 b) := by
    change nativeKoszulHPullKernelApp31 f s i
        (nativeKoszulFiberPair31 s i x.1 (nativeKoszulFiberSnd31 s i x)) =
      nativeKoszulHPullKernelApp31 f s i
        (nativeKoszulFiberPair31 s i y.1 (nativeKoszulFiberSnd31 s i y))
    simpa only [nativeKoszulFiberPair_eta31] using h
  rw [nativeKoszulHPullKernelApp_pair31,nativeKoszulHPullKernelApp_pair31] at h'
  have hz : x.1 = y.1 := by
    have h₀ : -x.1 = -y.1 := congrArg Prod.fst h'
    have h₁ := congrArg (fun c : Z.base.cochain.X (i+(-1)) => -c) h₀
    simpa only [neg_neg] using h₁
  have hab₀ := congrArg (nativeKoszulFiberSnd31 (nativeKoszulHPullDiff31 f s) i) h'
  rw [nativeKoszulFiberSnd_pair31,nativeKoszulFiberSnd_pair31] at hab₀
  have hab : a = b := congrArg Prod.snd hab₀
  calc
    x = nativeKoszulFiberPair31 s i x.1 a := (nativeKoszulFiberPair_eta31 s i x).symm
    _ = nativeKoszulFiberPair31 s i y.1 b := by rw [hz,hab]
    _ = y := nativeKoszulFiberPair_eta31 s i y

theorem nativeKoszulHPullKernelApp_kind31 (i : ℤ) (z : (nativeKoszulHPull31 f s).base.cochain.X i)
    (hz : (nativeKoszulHPull_left31 f s).val.app i z = 0) :
    ∃ x, nativeKoszulHPullKernelApp31 f s i x = z := by
  let y := (nativeKoszulFiberSnd31 (nativeKoszulHPullDiff31 f s) i z).2
  have hp : (0,y) = nativeKoszulFiberSnd31 (nativeKoszulHPullDiff31 f s) i z :=
    Prod.ext hz.symm rfl
  refine ⟨nativeKoszulFiberPair31 s i (-z.1) y,?_⟩
  rw [nativeKoszulHPullKernelApp_pair31,neg_neg,hp,nativeKoszulFiberPair_eta31]

theorem nativeKoszulHPullKernelApp_zero31 (i : ℤ) (x : (nativeKoszulFiber31 s).base.cochain.X i) :
    (nativeKoszulHPull_left31 f s).val.app i (nativeKoszulHPullKernelApp31 f s i x) = 0 := by
  rw [← nativeKoszulFiberPair_eta31 s i x,nativeKoszulHPullKernelApp_pair31,nativeKoszulHPull_left_pair31]

theorem nativeKoszulHPull_cover31 (hs : quasi31 F s) : Cover (nativeKoszulHPull_left31 f s).val := by
  constructor
  · intro i x
    exact ⟨nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) i 0 (x,0),
      nativeKoszulHPull_left_pair31 f s i 0 x 0⟩
  · intro n z hz hp
    obtain ⟨x,hx⟩ := nativeKoszulHPullKernelApp_kind31 f s (n+1) z hp
    have hx₀ : (nativeKoszulFiber31 s).base.cochain.d (n+1) x = 0 := by
      let j := nativeKoszulHPullKernelApp31 f s ((n+1)+1)
      have hj : j ((nativeKoszulFiber31 s).base.cochain.d (n+1) x) = 0 :=
        (nativeKoszulHPullKernelApp_d31 f s (n+1) x).symm.trans
          ((congrArg ((nativeKoszulHPull31 f s).base.cochain.d (n+1)) hx).trans hz)
      exact nativeKoszulHPullKernelApp_injective31 f s ((n+1)+1) (hj.trans (map_zero j).symm)
    obtain ⟨a,ha⟩ := nativeKoszulFiber_acyclic_of_quasi31 s hs n x hx₀
    exact ⟨nativeKoszulHPullKernelApp31 f s n a,
      (nativeKoszulHPullKernelApp_d31 f s n a).trans
        ((congrArg (nativeKoszulHPullKernelApp31 f s (n+1)) ha).trans hx),
      nativeKoszulHPullKernelApp_zero31 f s n a⟩

theorem nativeKoszulHPull_homotopy31 :
    nativeKoszulHomotopyRel31 F (nativeKoszulHPull_left31 f s ≫ f)
      (nativeKoszulHPull_right31 f s ≫ s) :=
  ⟨nativeKoszulFiberHom31 (nativeKoszulHPullDiff31 f s),
    nativeKoszulFiberHom_delta31 (nativeKoszulHPullDiff31 f s),
    nativeKoszulFiberHom_anti31 (nativeKoszulHPullDiff31 f s)⟩

#print axioms nativeKoszulHPullKernelApp_injective31
#print axioms nativeKoszulHPullKernelApp_kind31
#print axioms nativeKoszulHPull_cover31
#print axioms nativeKoszulHPull_homotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
