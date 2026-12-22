import HigherReconstruction.HHBarSmithPackSplits
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Smith
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {k A B I U V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    {α β : I →₀ ℕ}
namespace Pack
/-! Two-fold split identity. Empty middle intervals are allowed here,
because we apply only maps whose empty component vanishes. -/
def chop (w : List A) (f : List A → List A → U) :
    U := ((splits w).map (fun p => f p.1 p.2)).sum

theorem chop_nil (f : List A → List A → U) : chop [] f = f [] [] := by simp [chop,splits]

theorem chop_cons (a : A) (w : List A) (f : List A → List A → U) :
    chop (a::w) f = f [] (a::w) + chop w (fun l r => f (a::l) r) := by
  rw [chop,splits,List.map_cons,List.map_map,List.sum_cons]; rfl

theorem chop_add (w : List A) (f g : List A → List A → U) :
    chop w (fun l r => f l r + g l r) = chop w f + chop w g := List.sum_map_add

theorem chop_mark (w : List A) (a : A) (v : List A) (f : List A → List A → U) :
    chop (w ++ a::v) f =
      chop w (fun l r => f l (r ++ a::v)) + chop v (fun l r => f (w ++ a::l) r) := by
  induction w generalizing f with
  | nil => rw [List.nil_append,chop_cons,chop_nil]; rfl
  | cons b w ih =>
    rw [List.cons_append,chop_cons,ih,chop_cons,add_assoc]
    rfl

def third (w : List A) (f : List A → List A → List A → U) :=
    chop w (fun l z => chop z (f l))

theorem middle (w : List A) (f : List A → List A → List A → U)
    (e : ∀ l r, f l [] r = 0) :
    ((insertionSites w).map fun p => f p.1 p.2.1 p.2.2).sum = third w f := by
  rw [insertionSites,third,chop]
  induction splits w with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨l,r⟩
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    change ((((splits r).filter _).map _).map _).sum = chop r (f l)
    rw [List.map_map,chop]
    induction splits r with
    | nil => rfl
    | cons a t ih =>
      rcases a with ⟨_ | ⟨b,m⟩,z⟩
      · rw [List.filter_cons_of_neg (by simp),ih,List.map_cons,List.sum_cons]
        simp [e]
      · rw [List.filter_cons_of_pos (by simp),List.map_cons,List.map_cons,List.sum_cons,
          List.sum_cons,ih]
        rfl

theorem third_mark (w : List A) (a : A) (v : List A)
    (f : List A → List A → List A → U) :
    third (w ++ a::v) f =
      third w (fun l m r => f l m (r ++ a::v)) +
      chop w (fun p q => chop v (fun l r => f p (q ++ a::l) r)) +
      third v (fun l m r => f (w ++ a::l) m r) := by
  rw [third,chop_mark]
  simp only [chop_mark,chop_add]
  rfl

#print axioms middle
#print axioms third_mark
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
