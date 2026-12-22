import HigherReconstruction.HR67SameFFractionOpenLift

/-! Construct the actual fraction point from the original two birational
opens and their isomorphism. Its composite is the fixed contraction,
over the literal fraction map. No injectivity of its restriction on
global sections is inferred from this square. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R]

theorem nativeSameFBirationalTargetOpen_nonempty (W : (Spec R).Opens) (h : Dense W.1) :
    Set.Nonempty W.1 := by
  classical
  by_contra hn
  have hz : W.1 = ∅ := by
    ext x
    constructor
    · intro hx
      exact (hn ⟨x, hx⟩).elim
    · intro hx
      exact hx.elim
  let p : Spec R := ⟨⊥, Ideal.bot_prime⟩
  have hm : p ∈ closure W.1 := h p
  have hm' : p ∈ closure (∅ : Set (Spec R)) :=
    Eq.mp (congrArg (fun V : Set (Spec R) => p ∈ closure V) hz) hm
  simpa only [closure_empty] using hm'

def nativeSameFGenericFromDenseOpenIso {U : X.Opens} {W : (Spec R).Opens}
    (e : (U : Scheme) ≅ (W : Scheme)) (h : Dense W.1) :
    Spec (NativeSameFFractionRing R) ⟶ X :=
  nativeSameFFractionLiftToOpen W (nativeSameFBirationalTargetOpen_nonempty W h) ≫ e.inv ≫ U.ι

theorem nativeSameFGenericFromDenseOpenIso_over (f : X ⟶ Spec R)
    {U : X.Opens} {W : (Spec R).Opens} (e : (U : Scheme) ≅ (W : Scheme))
    (h : Dense W.1) (same : U.ι ≫ f = e.hom ≫ W.ι) :
    nativeSameFGenericFromDenseOpenIso e h ≫ f = Spec.map (nativeSameFFractionMap R) := by
  let l := nativeSameFFractionLiftToOpen W (nativeSameFBirationalTargetOpen_nonempty W h)
  change (l ≫ e.inv ≫ U.ι) ≫ f = _
  calc
    _ = l ≫ e.inv ≫ (U.ι ≫ f) := by simp only [Category.assoc]
    _ = l ≫ (e.inv ≫ e.hom) ≫ W.ι := by simp only [same, Category.assoc]
    _ = l ≫ W.ι := by rw [e.inv_hom_id, Category.id_comp]
    _ = _ := nativeSameFFractionLiftToOpen_over W (nativeSameFBirationalTargetOpen_nonempty W h)

#print axioms nativeSameFBirationalTargetOpen_nonempty
#print axioms nativeSameFGenericFromDenseOpenIso_over
end HigherReconstruction.D5ActualAffine
end
