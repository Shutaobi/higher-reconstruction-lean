import HigherReconstruction.DiagonalCobarTotal

/-! # The signed differential induced on every enriched Hom column -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Cobar
variable (S : Cobar Q)

variable (P : ModuleR Q)

def shift (i : ℕ) (n : ℤ) :
    (maps P (S.col i)).X n →ₗ[Λ] (maps P (S.col (i+1))).X (n+1) where
  toFun z := ⟨fun X q t e => by
    obtain ⟨rfl⟩ : n+q+1=t := by have h := e.down;omega
    exact (S.b i X (n+q)).comp (z.val X q _ ⟨rfl⟩),by
      intro X Z q r s t m a b c e g x
      obtain ⟨rfl⟩ : n+q+1=t := by omega
      obtain ⟨rfl⟩ : n+s+1=m := by omega
      change S.b i X (n+s) (z.val X s (n+s) ⟨rfl⟩ (P.act q r s a g x)) =
        (S.col (i+1)).act _ _ _ e g (S.b i Z (n+q) (z.val Z q (n+q) ⟨rfl⟩ x))
      rw [z.property a rfl rfl (show n+q+r=n+s by omega),S.b_act]⟩
  map_add' x y := by
    apply graded_ext
    intro X q t e a
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    exact map_add (S.b _ _ _) _ _
  map_smul' c x := by
    apply graded_ext
    intro X q t e a
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    exact map_smul (S.b _ _ _) c _

theorem shift_at (i : ℕ) (z : (maps P (S.col i)).X n) (X : Q.Obj) (e : n+q=t)
    (x : (P.c X).X q) :
    (S.shift P i n z).val X q (t+1) ⟨shifted e⟩ x = S.b i X t (z.val X q t ⟨e⟩ x) := by
  subst t
  rfl

theorem shift_sq (i : ℕ) (z : (maps P (S.col i)).X n) :
    S.shift P (i+1) (n+1) (S.shift P i n z) = 0 := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : n+q+1+1=t := by omega
  rw [shift_at S P (i+1) _ X (shifted (rfl : n+q=n+q)),shift_at S P i _ X rfl,S.b_sq]
  rfl

theorem shift_d (i : ℕ) (z : (maps P (S.col i)).X n) :
    (maps P (S.col (i+1))).d (n+1) (S.shift P i n z) =
      -S.shift P i (n+1) ((maps P (S.col i)).d n z) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : n+q+1+1=t := by omega
  change ((maps P (S.col (i+1))).d (n+1) (S.shift P i n z)).val X q (n+q+1+1) ⟨e⟩ x =
    -(S.shift P i (n+1) ((maps P (S.col i)).d n z)).val X q (n+q+1+1) ⟨e⟩ x
  rw [maps_d _ X (shifted (rfl : n+q=n+q)),shift_at S P i _ X rfl,
    shift_at S P i _ X (show n+(q+1)=n+q+1 by omega),S.b_d,
    shift_at S P i _ X (shifted (rfl : n+q=n+q)),maps_d z X rfl,
    map_sub,twist_map,twist_succ]
  abel

#print axioms shift_sq
#print axioms shift_d
end Cobar
end
end HigherReconstruction.DiagonalEnriched
