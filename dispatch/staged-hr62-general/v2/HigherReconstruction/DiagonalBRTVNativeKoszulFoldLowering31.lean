import HigherReconstruction.DiagonalBRTVNativeKoszulFoldContractionTotal31

/-! On the original bounded total carrier a map lowering degree by two
is nilpotent, proved by actual support at each summand. The correction in
the curved Fold formula has precisely that degree drop. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldTotalLowers31 (p : ℕ) (f : Module.End (P k I) (foldTotalCarrier31 A)) : Prop :=
  ∀ i (x : A.base.cochain.X i), ∃ z : A.base.cochain.X (i-(p:ℤ)),
    f (foldTotalIn31 A i x) = foldTotalIn31 A (i-(p:ℤ)) z

theorem foldTotalLowers_add31 {p : ℕ} {f g : Module.End (P k I) (foldTotalCarrier31 A)}
    (hf : foldTotalLowers31 A p f) (hg : foldTotalLowers31 A p g) :
    foldTotalLowers31 A p (f+g) := by
  intro i x
  obtain ⟨y,hy⟩ := hf i x
  obtain ⟨z,hz⟩ := hg i x
  refine ⟨y+z,?_⟩
  change f (foldTotalIn31 A i x) + g (foldTotalIn31 A i x) = _
  rw [hy,hz,map_add]

theorem foldTotalLowers_mul31 {p q : ℕ} {f g : Module.End (P k I) (foldTotalCarrier31 A)}
    (hf : foldTotalLowers31 A p f) (hg : foldTotalLowers31 A q g) :
    foldTotalLowers31 A (p+q) (f*g) := by
  intro i x
  obtain ⟨y,hy⟩ := hg i x
  obtain ⟨z,hz⟩ := hf (i-(q:ℤ)) y
  let e : i-(q:ℤ)-(p:ℤ) = i-((p+q:ℕ):ℤ) := by omega
  refine ⟨castComponent A.base e z,?_⟩
  change f (g (foldTotalIn31 A i x)) = _
  rw [hy,hz,foldTotalIn_cast31]

theorem foldTotalLowers_powTwo31 {f : Module.End (P k I) (foldTotalCarrier31 A)}
    (hf : foldTotalLowers31 A 2 f) (n : ℕ) : foldTotalLowers31 A (2*n) (f^n) := by
  induction n with
  | zero =>
    intro i x
    refine ⟨castComponent A.base (show i=i-((2*0:ℕ):ℤ) by omega) x,?_⟩
    exact (foldTotalIn_cast31 A _ x).symm
  | succ n ih =>
    rw [pow_succ',show 2*(n+1) = 2+2*n by omega]
    exact foldTotalLowers_mul31 A hf ih

theorem foldTotalLowers_nilpotent31 {f : Module.End (P k I) (foldTotalCarrier31 A)}
    (hf : foldTotalLowers31 A 2 f) : ∃ n : ℕ, f^n=0 := by
  let n := (A.base.upper-A.base.lower+1).toNat+1
  refine ⟨n,?_⟩
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change f^n (foldTotalIn31 A i x) = 0
  by_cases hi : A.base.upper < i
  · have hx : x=0 := A.base.outside_zero i (Or.inr hi) x
    rw [hx,map_zero,map_zero]
  · obtain ⟨z,hz⟩ := foldTotalLowers_powTwo31 A hf n i x
    have hb : i-((2*n:ℕ):ℤ)<A.base.lower := by dsimp only [n]; omega
    have hz0 : z=0 := A.base.outside_zero _ (Or.inl hb) z
    exact hz.trans (by rw [hz0,map_zero])

theorem foldTotalH_lowers31 : foldTotalLowers31 A 1 (foldTotalH31 A) := by
  intro i x
  let e : target i (-1) = i-((1:ℕ):ℤ) := by rw [target_eq]; omega
  exact ⟨castComponent A.base e (A.action.h i x),
    (foldTotalH_on31 A i x).trans (foldTotalIn_cast31 A e _).symm⟩

theorem foldOrdContractionTotal_lowers31 (C : FoldIndexContraction31 A.base) :
    foldTotalLowers31 A 1 (foldOrdContractionTotal31 A C) := by
  intro i x
  exact ⟨C.h (i-1) (castComponent A.base (show i=(i-1)+1 by omega) x),foldOrdContractionTotal_on31 A C i x⟩

theorem foldCurvatureCorrection_nilpotent31 (C : FoldIndexContraction31 A.base) :
    ∃ n : ℕ, (foldTotalH31 A * foldOrdContractionTotal31 A C +
      foldOrdContractionTotal31 A C * foldTotalH31 A)^n=0 :=
  foldTotalLowers_nilpotent31 A (foldTotalLowers_add31 A
    (foldTotalLowers_mul31 A (foldTotalH_lowers31 A) (foldOrdContractionTotal_lowers31 A C))
    (foldTotalLowers_mul31 A (foldOrdContractionTotal_lowers31 A C) (foldTotalH_lowers31 A)))

#print axioms foldTotalLowers_add31
#print axioms foldTotalLowers_mul31
#print axioms foldTotalLowers_powTwo31
#print axioms foldTotalLowers_nilpotent31
#print axioms foldCurvatureCorrection_nilpotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
