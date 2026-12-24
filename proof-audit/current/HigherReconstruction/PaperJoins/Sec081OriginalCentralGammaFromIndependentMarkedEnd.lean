import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector

/-! A marked independent *algebra* presentation of the central surface is
enough: the original Γ-module, a choice of its identification with the
McKay module, and agreement with all the arrow actions need not be inputs.
The one marked free vertex and its chosen unit determine them. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- The original model's rank-one endomorphism; v need not be a basis of N. -/
def originalMarkedRankOneOp81 {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    (l : N →ₗ[S] S) (v : N) : Module.End S N where
  toFun x := l x • v
  map_add' x y := (congrArg (fun s : S => s • v) (l.map_add x y)).trans (add_smul _ _ _)
  map_smul' r x := (congrArg (fun s : S => s • v) (l.map_smul r x)).trans (mul_smul _ _ _)

variable {Y : Scheme.{u}} {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
  (b : S →+* chartRing (⊤ : Y.Opens)) {V : Y.Modules}

/-- The concrete Γ(V) ≃ N produced by the independent normalized McKay
algebra presentation. Under it the actual Γ-action is literally the
given algebra action. No action square or Γ(V) ≃ N is assumed. -/
theorem originalCentralGammaEquivFromIndependentMarkedEnd81
    (p : V ⟶ nativeStructureModule Y) (j : nativeStructureModule Y ⟶ V) (split : j ≫ p = 𝟙 _)
    (l : N →ₗ[S] S) (v : N) (lv : l v = 1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra b V; CategoryTheory.End V ≃ₐ[S] Module.End S N)
    (mark : φ (CategoryTheory.End.of (p ≫ j)) = originalMarkedRankOneOp81 l v) :
    letI := nativeActualGlobalSectionBaseModule b V
    ∃ E : NativeActualGlobalSections V ≃ₗ[S] N,
      (E (originalFreeUnitVector81 j) = v) ∧
      (∀ (g : CategoryTheory.End V) (x : NativeActualGlobalSections V),
        E (nativeActualGlobalEndPush b V g x) = φ g (E x)) ∧ Function.Bijective (nativeActualGlobalEndPush b V) := by
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule b V
  let C := nativeActualOriginalGlobalSectionColumn b p
  let E : NativeActualGlobalSections V →ₗ[S] N :=
    ((LinearMap.applyₗ (R := S) v).comp φ.toLinearEquiv.toLinearMap).comp C
  let u := originalFreeUnitVector81 j
  let q := nativeActualGlobalEndPush b V
  have rankRead (n : N) : originalMarkedRankOneOp81 l n v = n := by
    change l v • n = n
    rw [lv, one_smul]
  have unit : E u = v := calc
    _ = φ (CategoryTheory.End.of (p ≫ j)) v := congrArg (fun g : CategoryTheory.End V => φ g v)
      (originalGeometricColumnFree81 b p j)
    _ = originalMarkedRankOneOp81 l v v := DFunLike.congr_fun mark v
    _ = v := rankRead v
  have square (g : CategoryTheory.End V) (x : NativeActualGlobalSections V) :
      E (q g x) = φ g (E x) := calc
    _ = φ (g * C x) v := congrArg (fun z : CategoryTheory.End V => φ z v)
      (originalGeometricColumnAction81 b p g x)
    _ = (φ g * φ (C x)) v := DFunLike.congr_fun (map_mul φ g (C x)) v
    _ = φ g (E x) := rfl
  have sur : Function.Surjective E := by
    intro n
    obtain ⟨g,hg⟩ := φ.surjective (originalMarkedRankOneOp81 l n)
    refine ⟨q g u, (square g u).trans ?_⟩
    rw [unit, hg]
    exact rankRead n
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro x hx
    have fixed : φ (C x) * originalMarkedRankOneOp81 l v = φ (C x) := calc
      _ = φ (C x) * φ (CategoryTheory.End.of (p ≫ j)) :=
        congrArg (fun r : Module.End S N => φ (C x) * r) mark.symm
      _ = φ (C x * (CategoryTheory.End.of (p ≫ j))) := (map_mul φ _ _).symm
      _ = φ (C x) := congrArg φ (originalGeometricColumnFixed81 b p j split x)
    have hg : φ (C x) = 0 := by
      apply LinearMap.ext
      intro n
      calc
        φ (C x) n = (φ (C x) * originalMarkedRankOneOp81 l v) n := (DFunLike.congr_fun fixed n).symm
        _ = φ (C x) (l n • v) := rfl
        _ = l n • φ (C x) v := (φ (C x)).map_smul _ _
        _ = 0 := (congrArg (fun w : N => l n • w) hx).trans (smul_zero _)
    exact (nativeActualOriginalGlobalSectionColumn_injective b p j split)
      ((φ.injective (hg.trans (map_zero φ).symm)).trans (map_zero C).symm)
  let e := LinearEquiv.ofBijective E ⟨inj,sur⟩
  refine ⟨e,unit,square,?_,?_⟩
  · intro g h eq
    apply φ.injective
    apply LinearMap.ext
    intro n
    obtain ⟨x,rfl⟩ := sur n
    exact (square g x).symm.trans ((congrArg E (DFunLike.congr_fun eq x)).trans (square h x))
  · intro L
    let B : Module.End S N := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
    obtain ⟨g,hg⟩ := φ.surjective B
    refine ⟨g,LinearMap.ext ?_⟩
    intro x
    apply e.injective
    exact (square g x).trans ((DFunLike.congr_fun hg (e x)).trans
      (congrArg (fun z => e (L z)) (e.symm_apply_apply x)))

#print axioms originalCentralGammaEquivFromIndependentMarkedEnd81
end HigherReconstruction.D5ActualAffine
end
