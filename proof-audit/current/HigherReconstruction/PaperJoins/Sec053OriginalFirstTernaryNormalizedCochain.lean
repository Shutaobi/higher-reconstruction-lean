import HigherReconstruction.PaperJoins.Sec053OriginalLHFirstOddTernary
import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceBinary
import HigherReconstruction.PeifferBridge

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarVariation HHBarMap HHPrimitive
universe u
variable {k : Type u} [Field k]

/-- Three ordered letters in the actual ordinary tensor algebra. -/
private def tripleRead53 {V B Z : Type u} [AddCommGroup V] [Module k V]
    [Ring B] [Algebra k B] [AddCommGroup Z] [Module k Z]
    (e : V →ₗ[k] B) (r : B →ₗ[k] Z) : V →ₗ[k] V →ₗ[k] V →ₗ[k] Z where
  toFun x := LinearMap.mk₂ k (fun y z => r (e x * e y * e z))
    (by intro y y' z; simp only [map_add,mul_add,add_mul])
    (by intro c y z; simp only [map_smul,mul_smul_comm,smul_mul_assoc])
    (by intro y z z'; simp only [map_add,mul_add])
    (by intro c y z; simp only [map_smul,mul_smul_comm])
  map_add' x x' := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    change r (e (x+x') * e y * e z) = r (e x * e y * e z) + r (e x' * e y * e z)
    simp only [map_add,add_mul]
  map_smul' c x := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    change r (e (c • x) * e y * e z) = c • r (e x * e y * e z)
    simp only [map_smul,smul_mul_assoc]

private theorem vanishOnSingles53 {I Z : Type u} [AddCommGroup Z] [Module k Z]
    (L : (I →₀ k) →ₗ[k] Z) (hs : ∀ i, L (Finsupp.single i 1) = 0) (x : I →₀ k) :
    L x = 0 := by
  have h : L = 0 := by
    apply Finsupp.lhom_ext
    intro i r
    have eq : Finsupp.single i r = r • Finsupp.single i (1:k) := by simp
    change L (Finsupp.single i r) = 0
    rw [eq,map_smul,hs,smul_zero]
  rw [h,LinearMap.zero_apply]

variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0] (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- Vanishing is on all vectors in the other two slots, not merely on
basis letters. Only the strict unit of the given source operation m is used. -/
private theorem ternaryOnSourceUnit53 (x y : Letters k F.frame.I) :
    let T := tripleRead53 (letter (k:=k) (A:=F.frame.I)) (taylor F.m)
    let u := Finsupp.single F.frame.unit (1:k)
    T u x y = 0 ∧ T x u y = 0 ∧ T x y u = 0 := by
  let T := tripleRead53 (letter (k:=k) (A:=F.frame.I)) (taylor F.m)
  let δ (a : F.frame.I) := Finsupp.single a (1:k)
  let u := δ F.frame.unit
  have atAtoms (i j l : F.frame.I) : T (δ i) (δ j) (δ l) = F.m [i,j,l] := by
    change taylor F.m (letter (Finsupp.single i (1:k)) * letter (Finsupp.single j (1:k)) *
      letter (Finsupp.single l (1:k))) = _
    have w3 : (word [i] : Words k _) * word [j] * word [l] = word [i,j,l] :=
      (congrArg (fun v : Words k F.frame.I => v * word [l]) (word_append [i] [j]).symm).trans
        (word_append ([i] ++ [j]) [l]).symm
    simp only [letter_single,one_smul,w3,taylor_word]
  have hl (i j : F.frame.I) : T u (δ i) (δ j) = 0 := by
    rw [show T u (δ i) (δ j) = F.m [F.frame.unit,i,j] from atAtoms _ _ _]
    apply F.unit.higher <;> simp
  have hm (i j : F.frame.I) : T (δ i) u (δ j) = 0 := by
    rw [show T (δ i) u (δ j) = F.m [i,F.frame.unit,j] from atAtoms _ _ _]
    apply F.unit.higher <;> simp
  have hr (i j : F.frame.I) : T (δ i) (δ j) u = 0 := by
    rw [show T (δ i) (δ j) u = F.m [i,j,F.frame.unit] from atAtoms _ _ _]
    apply F.unit.higher <;> simp
  refine ⟨?_,?_,?_⟩
  · exact vanishOnSingles53 ((T u).flip y)
      (fun i => vanishOnSingles53 (T u (δ i)) (hl i) y) x
  · exact vanishOnSingles53 ((T.flip u).flip y)
      (fun i => vanishOnSingles53 (T (δ i) u) (hm i) y) x
  · exact vanishOnSingles53 ((T.flip y).flip u)
      (fun i => vanishOnSingles53 ((T (δ i)).flip u) (hr i) y) x

variable {C Ω : Type u} [CommRing C] [AddCommGroup Ω] [Module k Ω] [Module C Ω]
  {s : (balanced W).Choice} {a : FixedPhi.Actions k C W.words.fragment.H0 Ω}
  (p : PeifferBridge.Coefficients (balanced W) s a)

/-- Signed ordinary read in the designated coefficient module, taken only
after the marked class has been identified with ker(bd). -/
private def oddToCoefficient53 : Letters k F.frame.I →ₗ[k] Ω :=
  p.e.toLinearMap.comp (-((fullHminus W).symm.toLinearMap.comp
    ((DFinsupp.lapply (-1)).comp F.frame.mark.toLinearMap)))

/-- The actual ternary cochain on A, with the user's specified coefficient
identification. This declaration does not assert Hochschild closedness. -/
def originalLHFirstTernaryCochain53 :
    W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] W.words.fragment.H0 →ₗ[k] Ω :=
  tripleRead53 (letter.comp (originalLHEvenSource53 W F))
    ((oddToCoefficient53 W F p).comp (taylor F.m))

/-- This is precisely p.e applied to the previous kernel-valued ternary, not
the Peiffer representative, a semi-linearly chosen replacement, or a new m₃. -/
theorem originalLHFirstTernaryCochain_apply53 (x y z : W.words.fragment.H0) :
    let E := (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
      (originalPeifferZeroCoordinates51 W F)).symm
    originalLHFirstTernaryCochain53 W F p x y z =
      p.e (originalLHFirstOddTernary53 W F (E x) (E y) (E z)) := rfl

theorem originalLHFirstTernaryCochain_normalized53 (x y : W.words.fragment.H0) :
    originalLHFirstTernaryCochain53 W F p 1 x y = 0 ∧
    originalLHFirstTernaryCochain53 W F p x 1 y = 0 ∧
    originalLHFirstTernaryCochain53 W F p x y 1 = 0 := by
  let E := originalLHEvenSource53 W F
  let T := tripleRead53 (letter (k:=k) (A:=F.frame.I)) (taylor F.m)
  let f := oddToCoefficient53 W F p
  change f (T (E 1) (E x) (E y)) = 0 ∧
    f (T (E x) (E 1) (E y)) = 0 ∧ f (T (E x) (E y) (E 1)) = 0
  have u : E 1 = Finsupp.single F.frame.unit 1 := originalLHEvenSource_one53 W F
  obtain ⟨h₁,h₂,h₃⟩ := ternaryOnSourceUnit53 W F (E x) (E y)
  rw [u]
  exact ⟨(congrArg f h₁).trans (map_zero f), (congrArg f h₂).trans (map_zero f),
    (congrArg f h₃).trans (map_zero f)⟩

#print axioms originalLHFirstTernaryCochain_apply53
#print axioms originalLHFirstTernaryCochain_normalized53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
