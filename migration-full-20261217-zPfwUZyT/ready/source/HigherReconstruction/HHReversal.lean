import HigherReconstruction.HHArityUnary

/-!
# Opposite algebras after (4.2): signed reversal of the actual bar

Inputs are suspended, so reversal has sign (-1)^(n + sum_{i<j} g_i g_j).
In particular it is minus the identity on a singleton and the identity
on the empty word. The extra n makes reversal compatible with the unit
convention in HHBarMap.Model. We compare the signs at *every* insertion.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
noncomputable section
variable {k A : Type*} [Field k]

def exponent (g : A → ℤ) : List A → ℤ
  | [] => 0
  | a :: w => 1 + g a * degree g w + exponent g w

@[simp] theorem degree_reverse (g : A → ℤ) (w : List A) :
    degree g w.reverse = degree g w := by simp [degree]

theorem exponent_append (g : A → ℤ) (l r : List A) :
    exponent g (l++r) = exponent g l + exponent g r + degree g l * degree g r := by
  induction l with
  | nil => simp [exponent,degree]
  | cons a l ih =>
    rw [List.cons_append, exponent, exponent, ih, degree_append]
    change _ = _ + (g a + degree g l) * degree g r
    ring

@[simp] theorem exponent_reverse (g : A → ℤ) (w : List A) :
    exponent g w.reverse = exponent g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, exponent_append, degree_reverse, ih, exponent]
    simp only [exponent, degree, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
    ring

def sign (k : Type*) [Field k] (g : A → ℤ) (w : List A) := koszulSign k (exponent g w)

theorem sign_cons (g : A → ℤ) (a : A) (w : List A) (ha : g a = -1) :
    sign k g (a::w) = -koszulSign k (degree g w) * sign k g w := by
  unfold sign
  rw [exponent, ha, koszulSign_add, koszulSign_add, sign_one, neg_one_mul, neg_one_mul,
    show -degree g w = degree g w + 2 * (-degree g w) by ring, sign_even]

theorem sign_snoc (g : A → ℤ) (w : List A) (a : A) (ha : g a = -1) :
    sign k g (w++[a]) = -koszulSign k (degree g w) * sign k g w := by
  have h := sign_cons (k:=k) g a w.reverse ha
  unfold sign at *
  rw [← exponent_reverse g (w++[a])]
  simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    degree_reverse, exponent_reverse] using h

def rev (k : Type*) [Field k] (g : A → ℤ) : Words k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun i => sign k g (FreeMonoid.toList i) •
    word (FreeMonoid.toList i).reverse

theorem rev_word (g : A → ℤ) (w : List A) :
    rev k g (word w) = sign k g w • word w.reverse := by
  change Finsupp.linearCombination k _ (Finsupp.single (FreeMonoid.ofList w) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

theorem rev_invol (g : A → ℤ) : (rev k g).comp (rev k g) = LinearMap.id := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, rev_word, map_smul, rev_word, List.reverse_reverse]
  unfold sign
  rw [exponent_reverse, sign_smul_involutive, LinearMap.id_apply]

theorem rev_twice (g : A → ℤ) (x : Words k A) : rev k g (rev k g x) = x :=
  LinearMap.congr_fun (rev_invol g) x

def flipSite (z : ThreePieces A) : ThreePieces A :=
  (z.2.2.reverse, z.2.1.reverse, z.1.reverse)

theorem flip_flip (z : ThreePieces A) : flipSite (flipSite z) = z := by
  simp [flipSite]

theorem flip_mem (w : List A) (z : ThreePieces A) :
    flipSite z ∈ insertionSites w.reverse ↔ z ∈ insertionSites w := by
  obtain ⟨l,m,r⟩ := z
  rw [flipSite, mem_insertionSites, mem_insertionSites]
  simp only [ne_eq, List.reverse_eq_nil_iff]
  rw [← List.reverse_inj, List.reverse_append, List.reverse_append]
  simp only [List.reverse_reverse, List.append_assoc]

theorem flip_perm (w : List A) :
    ((insertionSites w).map flipSite).Perm (insertionSites w.reverse) := by
  apply (List.perm_ext_iff_of_nodup ((insertionSites_nodup w).map
    (Function.LeftInverse.injective (@flip_flip A))) (insertionSites_nodup _)).mpr
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (flip_mem w _).mpr hx
  · intro hz
    refine List.mem_map.mpr ⟨flipSite z, (flip_mem w _).mp ?_, flip_flip _⟩
    rwa [flip_flip]

/-- Reversal for a homogeneous linear combination in the middle slot. -/
def middleExponent (g : A → ℤ) (l r : List A) (j : ℤ) : ℤ :=
  exponent g l + 1 + degree g l * j + exponent g r + (degree g l + j) * degree g r

theorem rev_middle (g : A → ℤ) (l r : List A) (x : Letters k A) (j : ℤ)
    (hx : ∀ a ∈ x.support, g a = j) :
    rev k g (word l * letter x * word r) =
      koszulSign k (middleExponent g l r j) • (word r.reverse * letter x * word l.reverse) := by
  have e : x = x.sum fun a t => t • Finsupp.single a 1 := by
    simp only [Finsupp.smul_single', mul_one, Finsupp.sum_single]
  rw [e, map_finsuppSum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul,
    map_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul, letter_single, one_smul, mul_smul_comm, smul_mul_assoc, map_smul,
      mul_smul_comm, smul_mul_assoc, ← word_append, ← word_append, rev_word]
  have eq : exponent g (l++[a]++r) = middleExponent g l r j := by
    rw [exponent_append, exponent_append, degree_append]
    simp only [middleExponent, exponent, degree, List.map_singleton, List.sum_singleton,
      List.map_nil,List.sum_nil, hx _ ha]
    ring
  unfold sign
  rw [eq, smul_comm (x a)]
  simp only [List.reverse_append, List.reverse_singleton, word_append, mul_assoc]

def opOps (g : A → ℤ) (m : List A → Letters k A) (w : List A) : Letters k A :=
  -(sign k g w • m w.reverse)

theorem reverse_site (g : A → ℤ) (m : List A → Letters k A)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (m w).support, g a = degree g w + 1)
    (l u r : List A) (hu : u ≠ []) :
    rev k g (insertAt g (opOps g m) (l,u,r)) =
      sign k g (l++u++r) • insertAt g m (flipSite (l,u,r)) := by
  have h : ∀ a ∈ (m u.reverse).support, g a = degree g u + 1 := by
    simpa only [degree_reverse] using grade u.reverse (by simpa using hu)
  simp only [insertAt, opOps, flipSite, degree_reverse, map_smul, map_neg, mul_neg,
    neg_mul, mul_smul_comm, smul_mul_assoc]
  rw [rev_middle _ _ _ _ _ h]
  unfold sign
  simp only [← neg_smul, smul_smul]
  have e : degree g l + (1 + (exponent g u + middleExponent g l r (degree g u + 1))) =
      exponent g (l++u++r) + degree g r + 2 * (1 + degree g l) := by
    rw [exponent_append, exponent_append, degree_append, middleExponent]
    ring
  rw [← neg_one_mul (koszulSign k (exponent g u) * _), ← sign_one,
    ← koszulSign_add, ← koszulSign_add, ← koszulSign_add, ← koszulSign_add, e, sign_even]

theorem rev_bar (g : A → ℤ) (m : List A → Letters k A)
    (grade : ∀ w, w ≠ [] → ∀ a ∈ (m w).support, g a = degree g w + 1) :
    (rev k g).comp (insertionBar g (opOps g m)) = (insertionBar g m).comp (rev k g) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rev_word, map_smul, insertionBar_word,
    insertionBar_word, map_list_sum, List.map_map, ← ((flip_perm w).map (insertAt g m)).sum_eq,
    List.map_map]
  have smul_list (xs : List (ThreePieces A)) (F : ThreePieces A → Words k A) (c : k) :
      c • (xs.map F).sum = (xs.map fun x => c • F x).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, smul_add, ih]
  rw [smul_list]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,U,r⟩ mem
  obtain ⟨e,hU⟩ := mem_insertionSites.mp mem
  subst w
  exact reverse_site g m grade l U r hU

end
end HigherReconstruction.HHArityCone.Opposite
