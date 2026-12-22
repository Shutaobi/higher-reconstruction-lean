import HigherReconstruction.DiagonalConeMapping

/-! # Graded maps out of a cone are pairs of graded maps -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
namespace Cells
variable (f : Natural M N) (J : ModuleR Q)


def join (n : ℤ) :
    (maps N J).X (n+1) × (maps M J).X n →ₗ[Λ] (maps (coneOf f) J).X (n+1) where
  toFun z := ⟨fun X q t e =>
    ((z.1.val X q t e).comp (LinearMap.fst _ _ _)) +
      ((z.2.val X (q+1) t ⟨by have := e.down;omega⟩).comp (LinearMap.snd _ _ _)),by
    intro X Y q r s t m a b c e g x
    change z.1.val X s m ⟨c⟩ (N.act q r s a g x.1) +
      z.2.val X (s+1) m ⟨by omega⟩ (M.act (q+1) r (s+1) (shifted a) g x.2) =
      J.act t r m e g (z.1.val Y q t ⟨b⟩ x.1 + z.2.val Y (q+1) t ⟨by omega⟩ x.2)
    rw [map_add,z.1.property a b c e,z.2.property (shifted a) (by omega) (by omega) e]⟩
  map_add' z w := by
    apply graded_ext
    intro X q t e x
    exact add_add_add_comm (z.1.val X q t ⟨e⟩ x.1) (w.1.val X q t ⟨e⟩ x.1)
      (z.2.val X (q+1) t ⟨by omega⟩ x.2) (w.2.val X (q+1) t ⟨by omega⟩ x.2)
  map_smul' a z := by
    apply graded_ext
    intro X q t e x
    exact (smul_add a (z.1.val X q t ⟨e⟩ x.1) (z.2.val X (q+1) t ⟨by omega⟩ x.2)).symm

theorem join_eq (z : (maps N J).X (n+1) × (maps M J).X n)
    (X : Q.Obj) (e : n+1+q=t) (x : ((coneOf f).c X).X q) :
    (join f J n z).val X q t ⟨e⟩ x =
      z.1.val X q t ⟨e⟩ x.1 + z.2.val X (q+1) t ⟨by omega⟩ x.2 := rfl

def cut (n : ℤ) (z : (maps (coneOf f) J).X (n+1)) :=
  ((before (fst f) J).app (n+1) z,times (show n+1 + -1=n by omega) z (snd f))

theorem cut_join (z : (maps N J).X (n+1) × (maps M J).X n) :
    cut f J n (join f J n z) = z := by
  apply Prod.ext
  · apply graded_ext
    intro X q t e x
    change (join f J n z).val X q t ⟨e⟩ (x,0) = _
    rw [join_eq]
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
  · apply graded_ext
    intro X q t e y
    obtain ⟨p,rfl⟩ : ∃ p : ℤ,q=p+1 := ⟨q-1,by omega⟩
    change (times (show n+1 + -1=n by omega) (join f J n z) (snd f)).val X (p+1) t ⟨e⟩ y = _
    rw [read_snd f _ X (show n+1+p=t by omega),join_eq]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

theorem join_cut (n : ℤ) (z : (maps (coneOf f) J).X (n+1)) :
    join f J n (cut f J n z) = z := by
  apply graded_ext
  intro X q t e x
  rw [join_eq]
  change z.val X q t ⟨e⟩ (x.1,0) +
    (times (show n+1 + -1=n by omega) z (snd f)).val X (q+1) t ⟨by omega⟩ x.2 = _
  rw [read_snd f z X e,← map_add]
  exact congrArg (z.val X q t ⟨e⟩) (Prod.ext (add_zero _) (zero_add _))

theorem join_bij (n : ℤ) : Function.Bijective (join f J n) :=
  ⟨Function.LeftInverse.injective (g:=cut f J n) (cut_join f J),
    Function.RightInverse.surjective (g:=cut f J n) (join_cut f J n)⟩

#print axioms join_bij
end Cells
end
end HigherReconstruction.DiagonalEnriched
