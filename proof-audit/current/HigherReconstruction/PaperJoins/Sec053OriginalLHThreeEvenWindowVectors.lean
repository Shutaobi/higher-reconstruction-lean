import HigherReconstruction.PaperJoins.Sec053OriginalLHThreeEvenWindowTaylor
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferZeroCoordinates

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarVariation HHBarMap HHPrimitive
universe u
variable {k : Type u} [Field k]

/- Extension on the actual supported letters, with independent slots. No
symmetrization, characteristic-zero assumption or finite-dimensionality. -/
private theorem onSupported53 {I Z : Type u} [AddCommGroup Z] [Module k Z]
    {S : Set I} (V : Submodule k Z) (f : (I →₀ k) → Z)
    (add : ∀ x y, f (x+y) = f x + f y)
    (smul : ∀ (r : k) x, f (r • x) = r • f x)
    (basis : ∀ i ∈ S, f (Finsupp.single i 1) ∈ V)
    {x : I →₀ k} (hx : x ∈ Finsupp.supported k k S) : f x ∈ V := by
  let g : (I →₀ k) →ₗ[k] Z := {toFun := f, map_add' := add, map_smul' := smul}
  have le : Finsupp.supported k k S ≤ V.comap g := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro v ⟨i,hi,rfl⟩
    exact basis i hi
  exact le hx

private theorem onThreeSupported53 {I Z : Type u} [AddCommGroup Z] [Module k Z]
    {S : Set I} (V : Submodule k Z) (f : (I →₀ k) → (I →₀ k) → (I →₀ k) → Z)
    (a₁ : ∀ x v y z, f (x+v) y z = f x y z + f v y z)
    (a₂ : ∀ x y v z, f x (y+v) z = f x y z + f x v z)
    (a₃ : ∀ x y z v, f x y (z+v) = f x y z + f x y v)
    (s₁ : ∀ (r : k) x y z, f (r • x) y z = r • f x y z)
    (s₂ : ∀ (r : k) x y z, f x (r • y) z = r • f x y z)
    (s₃ : ∀ (r : k) x y z, f x y (r • z) = r • f x y z)
    (basis : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      f (Finsupp.single a 1) (Finsupp.single b 1) (Finsupp.single c 1) ∈ V)
    {x y z : I →₀ k} (hx : x ∈ Finsupp.supported k k S)
    (hy : y ∈ Finsupp.supported k k S) (hz : z ∈ Finsupp.supported k k S) :
    f x y z ∈ V := by
  refine onSupported53 V (fun u => f u y z) (fun u v => a₁ u v y z)
    (fun r u => s₁ r u y z) ?_ hx
  intro a ha
  let A := Finsupp.single a (1 : k)
  refine onSupported53 V (fun u => f A u z) (fun u v => a₂ A u v z)
    (fun r u => s₂ r A u z) ?_ hy
  intro b hb
  let B := Finsupp.single b (1 : k)
  exact onSupported53 V (f A B) (a₃ A B) (fun r u => s₃ r A B u)
    (basis a ha b hb) hz

variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
    [Nontrivial W.words.fragment.H0] (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- The three-even equation on genuine arbitrary lifted degree-zero vectors,
not just on the labels of the transfer. The inputs are the exact submodule in
`originalPeifferZeroCoordinates51`; both occurrences of F₂ and the linear
extension of the suspended ternary operation are the original Taylor maps. -/
theorem originalLHThreeEvenWindowVectors53
    (x y z : Finsupp.supported k k {a : F.frame.I | F.frame.wt a = -1}) :
    let R := originalWindowRows53 W F
    let M := taylor F.m
    R (letter (M (letter x.val * letter y.val * letter z.val))) +
      R (letter (M (letter x.val * letter y.val)) * letter z.val) -
      R (letter x.val * letter (M (letter y.val * letter z.val))) =
    -(R (letter x.val) * R (letter y.val * letter z.val)) +
       R (letter x.val * letter y.val) * R (letter z.val) := by
  classical
  let R := originalWindowRows53 W F
  let M := taylor F.m
  let δ (a b c : Letters k F.frame.I) : (window W).T :=
    (R (letter (M (letter a * letter b * letter c))) +
      R (letter (M (letter a * letter b)) * letter c) -
      R (letter a * letter (M (letter b * letter c)))) -
    (-(R (letter a) * R (letter b * letter c)) + R (letter a * letter b) * R (letter c))
  have two (a b : F.frame.I) : (word [a] : Words k _) * word [b] = word [a,b] :=
    (word_append [a] [b]).symm
  have three (a b c : F.frame.I) : (word [a,b] : Words k _) * word [c] = word [a,b,c] :=
    (word_append [a,b] [c]).symm
  apply sub_eq_zero.mp
  change δ x.val y.val z.val = 0
  suffices h : δ x.val y.val z.val ∈ (⊥ : Submodule k (window W).T) from h
  refine onThreeSupported53 (⊥ : Submodule k (window W).T) δ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ x.property y.property z.property
  · intro a v b c
    simp only [δ,map_add,add_mul]
    abel
  · intro a b v c
    simp only [δ,map_add,mul_add,add_mul]
    abel
  · intro a b c v
    simp only [δ,map_add,mul_add]
    abel
  · intro r a b c
    simp only [δ,map_smul,smul_mul_assoc,smul_sub,smul_add,smul_neg]
  · intro r a b c
    simp only [δ,map_smul,mul_smul_comm,smul_mul_assoc,smul_sub,smul_add,smul_neg]
  · intro r a b c
    simp only [δ,map_smul,mul_smul_comm,smul_sub,smul_add,smul_neg]
  · intro a ha b hb c hc
    change δ _ _ _ = 0
    simp only [δ,M,letter_single,one_smul,two,three,taylor_word]
    exact sub_eq_zero.mpr (originalLHThreeEvenWindowTaylor53 W F a b c ha hb hc)

/-- The same actual suspended ternary lands entirely in ordinary degree −1;
this is not a projection of an inhomogeneous operation. -/
theorem originalLHThreeEvenWindowOddSupport53
    (x y z : Finsupp.supported k k {a : F.frame.I | F.frame.wt a = -1}) :
    taylor F.m (letter x.val * letter y.val * letter z.val) ∈
      Finsupp.supported k k {a : F.frame.I | F.frame.wt a = -2} := by
  classical
  let T (a b c : Letters k F.frame.I) := taylor F.m (letter a * letter b * letter c)
  refine onThreeSupported53 _ T ?_ ?_ ?_ ?_ ?_ ?_ ?_ x.property y.property z.property
  · intro a v b c; simp only [T,map_add,add_mul]
  · intro a b v c; simp only [T,map_add,mul_add,add_mul]
  · intro a b c v; simp only [T,map_add,mul_add]
  · intro r a b c; simp only [T,map_smul,smul_mul_assoc]
  · intro r a b c; simp only [T,map_smul,mul_smul_comm,smul_mul_assoc]
  · intro r a b c; simp only [T,map_smul,mul_smul_comm]
  · intro a ha b hb c hc
    have word3 : (word [a] : Words k _) * word [b] * word [c] = word [a,b,c] :=
      (congrArg (fun v : Words k F.frame.I => v * word [c]) (word_append [a] [b]).symm).trans
        (word_append ([a] ++ [b]) [c]).symm
    simp only [T,letter_single,one_smul,word3,taylor_word]
    apply (Finsupp.mem_supported k _).mpr
    intro t ht
    have eq := F.minimal.grade [a,b,c] t ht
    change F.frame.wt a = -1 at ha
    change F.frame.wt b = -1 at hb
    change F.frame.wt c = -1 at hc
    change F.frame.wt t = -2
    simpa [degree,ha,hb,hc] using eq

#print axioms originalLHThreeEvenWindowVectors53
#print axioms originalLHThreeEvenWindowOddSupport53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
