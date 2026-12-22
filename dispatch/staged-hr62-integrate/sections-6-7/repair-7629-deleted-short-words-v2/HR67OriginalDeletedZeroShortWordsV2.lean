import HigherReconstruction.GZLiteralRecognitionOrder
import HigherReconstruction.GRGamma
import HigherReconstruction.GRPaths

/-! Degree zero and an arbitrary finite length cut of the actual paths
avoiding the free vertex. The only letters read here are the original
forward arrows of the very same surviving reindexing. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Relabel
open CompletedQuotient CompletedGinzburg Literal
variable {J K : Type} {q : GradedQuiver (Option Unit) J}
  (L : Relabel q none (bouquet K))

abbrev OriginalDeletedZeroShort (q : GradedQuiver (Option Unit) J) (N : ℕ) :=
  {p : (gamma q).Miss none //
    Literal.degree (Option Unit) (Letter (Option Unit) J) (gamma q) p.val = 0 ∧
      p.val.arrows.length ≤ N}

private theorem originalDeletedZeroPath_degree (p : (gamma (bouquet K)).Path) :
    Literal.degree (Option Unit) (Letter (Option Unit) J) (gamma q) (L.graded.forward p).val =
      Literal.degree PUnit (Letter PUnit K) (gamma (bouquet K)) p :=
  congrArg (fun n : ℕ => -(n : ℤ)) (L.degree p.arrows)

theorem originalDeletedZeroWord_arrows (w : List K) :
    (L.graded.forward (wordPoint w).val).val.arrows =
      w.map (fun a : K => original (I:=Option Unit) (L.a a)) := by
  change (w.map (original (I:=PUnit))).map L.letter = _
  rw [List.map_map]
  have h : (L.letter ∘ (original (I:=PUnit) (J:=K))) =
      (fun a : K => original (I:=Option Unit) (L.a a)) :=
    funext (fun a => L.letter_orig a)
  exact congrArg (fun f : K → Letter (Option Unit) J => w.map f) h

theorem originalDeletedZeroWord_length (w : List K) :
    (L.graded.forward (wordPoint w).val).val.arrows.length = w.length := by
  rw [originalDeletedZeroWord_arrows L w, List.length_map]

def originalDeletedZeroShortWord (N : ℕ) (w : {w : List K // w.length ≤ N}) :
    OriginalDeletedZeroShort q N :=
  ⟨L.graded.forward (wordPoint w.val).val,
    (originalDeletedZeroPath_degree L (wordPoint w.val).val).trans (wordPoint w.val).property,
    (originalDeletedZeroWord_length L w.val).le.trans w.property⟩

theorem originalDeletedZeroShortWord_bijective (N : ℕ) :
    Function.Bijective (originalDeletedZeroShortWord L N) := by
  constructor
  · intro w u h
    have htag : Function.Injective (fun a : K => original (I:=Option Unit) (L.a a)) :=
      fun _ _ hab => L.ainj (Sum.inl.inj (Sum.inl.inj hab))
    have hp := congrArg (fun p : OriginalDeletedZeroShort q N => p.val.val.arrows) h
    apply Subtype.ext
    exact (List.map_injective_iff.mpr htag)
      ((originalDeletedZeroWord_arrows L w.val).symm.trans
        (hp.trans (originalDeletedZeroWord_arrows L u.val)))
  · intro p
    obtain ⟨z,hz⟩ := L.graded.surjective p.val
    have hd : Literal.degree PUnit (Letter PUnit K) (gamma (bouquet K)) z = 0 :=
      (originalDeletedZeroPath_degree L z).symm.trans
        ((congrArg (fun v : (gamma q).Miss none =>
          Literal.degree (Option Unit) (Letter (Option Unit) J) (gamma q) v.val) hz).trans p.property.1)
    let b : BouquetPathZero K := ⟨z,hd⟩
    obtain ⟨w,hw⟩ := wordPoint_surj b
    have hp : L.graded.forward (wordPoint w).val = p.val :=
      (congrArg (fun w₀ : BouquetPathZero K => L.graded.forward w₀.val) hw).trans hz
    have hl : w.length ≤ N := by
      calc
        w.length = (L.graded.forward (wordPoint w).val).val.arrows.length :=
          (originalDeletedZeroWord_length L w).symm
        _ = p.val.val.arrows.length := congrArg (fun m : (gamma q).Miss none => m.val.arrows.length) hp
        _ ≤ N := p.property.2
    exact ⟨⟨w,hl⟩,Subtype.ext hp⟩

#print axioms originalDeletedZeroWord_arrows
#print axioms originalDeletedZeroShortWord_bijective
end HigherReconstruction.PCDual.GZ.Relabel
end
