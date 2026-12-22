import HigherReconstruction.HHBarCharBiActualMiddleBiactionExtension

/-! A native top word has unique left and right atoms and middle word.
Consequently the typed extension coefficient reads the very supplied
actual triple, not merely a choice of decomposition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalOrdinary

universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}

theorem actualTopWordPieces_eq {n : ℕ} {q : ℤ} {i : actualTopWordIndexSet g n q}
    (s t : ActualTopWordPieces i) : s = t := by
  rcases s with ⟨a,w,c,hs,hlen,hd⟩
  rcases t with ⟨a',w',c',ht,hlen',hd'⟩
  have h : a :: (w++[c]) = a' :: (w'++[c']) := hs.trans ht.symm
  obtain ⟨ha,hrest⟩ := List.cons.inj h
  have hr : c :: w.reverse = c' :: w'.reverse := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using
      congrArg List.reverse hrest
  obtain ⟨hc,hwrev⟩ := List.cons.inj hr
  have hw : w = w' := by simpa only [List.reverse_reverse] using congrArg List.reverse hwrev
  cases ha
  cases hc
  cases hw
  rfl

variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {N : Cochain.{u,max u v} k} (T : Biaction B N)

theorem actualFreeBiactionWordValue_ofPieces {n : ℕ} {q : ℤ} (p : ℤ)
    (f : ∀ r : ℤ, (actualMiddleComplex D n).X r →ₗ[k] N.X (p+r))
    {i : actualTopWordIndexSet g n q} (w : ActualTopWordPieces i) :
    actualFreeBiactionWordValue F T n p q f i =
      koszulSign k (p*(g w.firstAtom+1)) •
        T.left (by have h := w.ordinary_degree; omega) (actualFrameAtom F w.firstAtom)
          (T.right rfl
            (f (degree g w.middleWord) (actualMiddleWord D n w.middleWord w.middle_length))
            (actualRightFrameAtom F w.lastAtom)) := by
  have he := actualTopWordPieces_eq (actualTopWordPieces i) w
  unfold actualFreeBiactionWordValue
  rw [he]

theorem extendActualMiddleBiaction_ofPieces {n : ℕ} {q : ℤ} (p : ℤ)
    (f : ∀ r : ℤ, (actualMiddleComplex D n).X r →ₗ[k] N.X (p+r))
    {i : actualTopWordIndexSet g n q} (w : ActualTopWordPieces i) :
    extendActualMiddleBiaction F T n p q f (actualTopBasisWord i) =
      koszulSign k (p*(g w.firstAtom+1)) •
        T.left (by have h := w.ordinary_degree; omega) (actualFrameAtom F w.firstAtom)
          (T.right rfl
            (f (degree g w.middleWord) (actualMiddleWord D n w.middleWord w.middle_length))
            (actualRightFrameAtom F w.lastAtom)) :=
  (extendActualMiddleBiaction_basis F T n p q f i).trans
    (actualFreeBiactionWordValue_ofPieces F T p f w)

#print axioms actualTopWordPieces_eq
#print axioms extendActualMiddleBiaction_ofPieces
end HigherReconstruction.Characteristic.DiagonalBar
