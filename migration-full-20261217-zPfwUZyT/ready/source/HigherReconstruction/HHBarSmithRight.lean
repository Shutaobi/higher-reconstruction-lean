import HigherReconstruction.HHBarSmithParity
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-!
## Right insertion as in Smith (2)–(3)

We retain the displayed tensor order (a_k,…,a₁) and weight g a = |a| − 1.
In a triple (l,b,r), r is precisely the suffix on the right of the
inserted operation. No reversal permutation of letters is used.
-/

namespace Smith

def adjust (g : A → ℤ) (m : List A → Letters k A) (w : List A) :=
  koszulSign k (1 + degree g w) • m w

@[simp] theorem invol (g : A → ℤ) (m : List A → Letters k A) :
    adjust g (adjust g m) = m := by
  funext w
  exact sign_smul_involutive _ _

theorem adjusted {m : List A → Letters k A} (hm : Parity g g 1 m) :
    Parity g g 1 (adjust g m) := by
  intro w a ha
  exact hm w a (Finsupp.support_smul ha)

def suffixAt (g : A → ℤ) (m : List A → Letters k A) (p : ThreePieces A) : Words k A :=
  koszulSign k (degree g p.2.2) • (word p.1 * letter (m p.2.1) * word p.2.2)

def rightBar (g : A → ℤ) (m : List A → Letters k A) : Words k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun w =>
    ((insertionSites (FreeMonoid.toList w)).map (suffixAt g m)).sum

theorem right_word (g : A → ℤ) (m : List A → Letters k A) (w : List A) :
    rightBar g m (word w) = ((insertionSites w).map (suffixAt g m)).sum := by
  let v : FreeMonoid A → Words k A :=
    fun i => ((insertionSites (FreeMonoid.toList i)).map (suffixAt g m)).sum
  change (Finsupp.linearCombination k v) (Finsupp.single (FreeMonoid.ofList w) (1:k)) =
    v (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=v) k 1 _).trans (one_smul _ _)

/-- Termwise computation, including both empty outer pieces. -/
theorem suffix_adjust (g : A → ℤ) (m : List A → Letters k A) (l b r : List A) :
    suffixAt g (adjust g m) (l,b,r) =
      (-koszulSign k (degree g (l++b++r))) • insertAt g m (l,b,r) := by
  simp only [suffixAt,adjust,insertAt,degree_append,map_smul,mul_smul_comm,
    smul_mul_assoc,smul_smul,neg_sign,← koszulSign_add]
  apply congrArg (fun s : k => s • _)
  apply sign_congr
  unfold Int.ModEq
  omega

theorem right_adjust (g : A → ℤ) (m : List A → Letters k A) (x : Words k A) :
    rightBar g (adjust g m) x = -insertionBar g m (parity g x) := by
  have e : rightBar g (adjust g m) = -(insertionBar g m).comp (parity g) := by
    apply ext_word
    intro w
    rw [right_word,LinearMap.neg_apply,LinearMap.comp_apply,parity_word,map_smul,
      insertionBar_word,← neg_smul]
    apply mapped_sum (LinearMap.id (R:=k))
    rintro ⟨l,b,r⟩ h
    obtain ⟨e,_⟩ := mem_insertionSites.mp h
    subst w
    exact suffix_adjust g m l b r
  exact LinearMap.congr_fun e x

end Smith

#print axioms Smith.adjusted
#print axioms Smith.suffix_adjust
#print axioms Smith.right_adjust
end HigherReconstruction.Characteristic.Unfold
