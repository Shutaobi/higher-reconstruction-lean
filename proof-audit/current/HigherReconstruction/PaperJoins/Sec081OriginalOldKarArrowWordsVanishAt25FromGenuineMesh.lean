import HigherReconstruction.GKCanonical
import HigherReconstruction.GKErase
import HigherReconstruction.FONil

/-! A direct path-radical cut on the ACTUAL affine D5 diagram, independent
of any Schur or binary-McKay representation. Kill the literal extending
idempotent; the existing finite-D5 mesh proof kills twelve consecutive
arrows. Lift two such zero words through the canonical sandwich ideal and
insert any original arrow between them. The sole corner condition is the
ordinary closed structural corner and its one free-vertex character.
No six original characters, matrix realization, or radical bound assumed. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open HigherReconstruction.BalancedModel
open Vanish
universe u
variable {K D : Type u} [Field K] [Ring D] [Algebra K D]
variable (H : Extended (fun _ => (0:K)) D)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def originalClosedKarLetter81 : Sum Bool Edge → D
  | .inl false => H.U
  | .inl true => H.Z
  | .inr a => H.X a

def originalClosedKarWord81 : List (Sum Bool Edge) → D
  | [] => 1
  | a :: w => originalClosedKarLetter81 H a * originalClosedKarWord81 w

private theorem originalClosedWordAppend81 (w z : List (Sum Bool Edge)) :
    originalClosedKarWord81 H (w++z) = originalClosedKarWord81 H w * originalClosedKarWord81 H z := by
  induction w with
  | nil => simp [originalClosedKarWord81]
  | cons a w ih => simp only [List.cons_append,originalClosedKarWord81,ih,mul_assoc]

private theorem originalFreeDeletionSeesOnlyFiniteWords81 (w : List (Sum Bool Edge)) :
    let q := out K (H.E none)
    let D' := erase (at_none H)
    q (originalClosedKarWord81 H w) = 0 ∨ ∃ z : List Edge, z.length = w.length ∧
      q (originalClosedKarWord81 H w) = (z.map D'.X).prod := by
  dsimp only
  induction w with
  | nil => exact Or.inr ⟨[],rfl,map_one _⟩
  | cons a w ih =>
    rcases ih with hz | ⟨v,hlen,hv⟩
    · exact Or.inl (by simp only [originalClosedKarWord81,map_mul,hz,mul_zero])
    · cases a with
      | inl b =>
        cases b
        · apply Or.inl
          change out K (H.E none) (H.U * originalClosedKarWord81 H w) = 0
          rw [map_mul,(removed (at_none H)).1,zero_mul]
        · apply Or.inl
          change out K (H.E none) (H.Z * originalClosedKarWord81 H w) = 0
          rw [map_mul,(removed (at_none H)).2,zero_mul]
      | inr a =>
        apply Or.inr
        refine ⟨a::v,by simpa only [List.length_cons] using congrArg Nat.succ hlen,?_⟩
        simp only [originalClosedKarWord81,originalClosedKarLetter81,map_mul,hv,List.map_cons,List.prod_cons]
        rfl

theorem originalActualFreeDeletionKillsTwelveLetters81 (w : List (Sum Bool Edge)) (hw : 12 ≤ w.length) :
    out K (H.E none) (originalClosedKarWord81 H w) = 0 := by
  obtain hz | ⟨v,hlen,hv⟩ := originalFreeDeletionSeesOnlyFiniteWords81 H w
  · exact hz
  · rw [hv]
    let E := erase (at_none H)
    have hc := Vanish.centered E (fun _ => map_zero _)
    exact Vanish.nilpotent hc v (hlen.symm ▸ hw)

private theorem originalFreeSandwichKillsBit81 {A B : Type u} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {e : A} {q : A →ₐ[K] B} (h : QuotientBy q e)
    {x y a : A} (hx : q x=0) (hy : q y=0)
    (van : ∀ b c : A, e*(b*a*c)*e=0) : x*a*y=0 := by
  apply h.sums (fun t => t*a*y=0) (by simp)
      (fun b c => ?_) (fun s t hs ht => by simp only [add_mul,hs,ht,zero_add]) x hx
  apply h.sums (fun t => (b*e*c)*a*t=0) (by simp)
      (fun v w => ?_) (fun s t hs ht => by simp only [mul_add,hs,ht,zero_add]) y hy
  calc
    (b*e*c)*a*(v*e*w) = b * (e*(c*a*v)*e) * w := by simp only [mul_assoc]
    _ = 0 := by rw [van,mul_zero,zero_mul]

theorem originalAll25ArrowsVanishOnOldKarFibreFromStructuralCorner81
    (χ : D →ₐ[K] K) (free : χ (H.E none)=1)
    (kills : ∀ a, χ (originalClosedKarLetter81 H a)=0)
    (structuralCorner : ∀ d : D, ∃ k : K, H.E none*d*H.E none = algebraMap K D k * H.E none)
    (w : List (Sum Bool Edge)) (hw : 25 ≤ w.length) : originalClosedKarWord81 H w=0 := by
  have hfree (a : Sum Bool Edge) (l r : D) :
      H.E none*(l*originalClosedKarLetter81 H a*r)*H.E none=0 := by
    obtain ⟨k,hk⟩ := structuralCorner (l*originalClosedKarLetter81 H a*r)
    have z : (0:K)=k := by simpa [free,kills] using congrArg χ hk
    rw [hk,← z,map_zero,zero_mul]
  let z := w.drop 12
  have lz : z.length = w.length-12 := List.length_drop
  cases hh : z with
  | nil => rw [hh] at lz; simp only [List.length_nil] at lz; omega
  | cons a v =>
    have hl : 12 ≤ (w.take 12).length := by rw [List.length_take]; omega
    have hr : 12 ≤ v.length := by rw [hh] at lz; simp only [List.length_cons] at lz; omega
    have hw' : w = w.take 12 ++ (a::v) := by
      rw [← hh]
      exact (List.take_append_drop 12 w).symm
    calc
      originalClosedKarWord81 H w = originalClosedKarWord81 H (w.take 12) *
          (originalClosedKarLetter81 H a * originalClosedKarWord81 H v) :=
        (congrArg (originalClosedKarWord81 H) hw').trans (originalClosedWordAppend81 H _ _)
      _ = 0 := by
        rw [← mul_assoc]
        exact originalFreeSandwichKillsBit81 (at_none H)
          (originalActualFreeDeletionKillsTwelveLetters81 H _ hl)
          (originalActualFreeDeletionKillsTwelveLetters81 H _ hr) (hfree a)

#print axioms originalActualFreeDeletionKillsTwelveLetters81
#print axioms originalAll25ArrowsVanishOnOldKarFibreFromStructuralCorner81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
end
