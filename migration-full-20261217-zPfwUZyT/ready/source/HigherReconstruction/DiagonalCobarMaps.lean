import HigherReconstruction.DiagonalCobarLinks

/-! # Hom into the totalization is the product of Hom columns with the signed differential -/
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

def pack (z : ∀ i, (maps P (S.col i)).X n) : (maps P S.total).X n :=
  ⟨fun X q t e => LinearMap.pi fun i => (z i).val X q t e,by
    intro X Y q r s t m a b c e g x
    exact funext fun i => (z i).property a b c e g x⟩

def view (i : ℕ) (n : ℤ) : (maps P S.total).X n →ₗ[Λ] (maps P (S.col i)).X n where
  toFun z := ⟨fun X q t e => (LinearMap.proj i).comp (z.val X q t e),by
    intro X Y q r s t m a b c e g x
    exact congrFun (z.property a b c e g x) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem view_pack (z : ∀ i, (maps P (S.col i)).X n) (i : ℕ) :
    S.view P i n (S.pack P z) = z i := rfl

theorem view_ext {z w : (maps P S.total).X n}
    (h : ∀ i, S.view P i n z = S.view P i n w) : z=w := by
  apply graded_ext
  intro X q t e x
  funext i
  exact congrArg (fun y : (maps P (S.col i)).X n => y.val X q t ⟨e⟩ x) (h i)

theorem view_at (i : ℕ) (z : (maps P S.total).X n) (X : Q.Obj) (e : n+q=t)
    (x : (P.c X).X q) :
    (S.view P i n z).val X q t ⟨e⟩ x = z.val X q t ⟨e⟩ x i := rfl

theorem twist_slot (X : Q.Obj) (m : ℤ) (z : (S.total.c X).X n) (i : ℕ) :
    twist m z i = twist m (z i) := by
  unfold twist
  split <;> rfl

theorem view_d_zero (z : (maps P S.total).X n) :
    S.view P 0 (n+1) ((maps P S.total).d n z) =
      (maps P (S.col 0)).d n (S.view P 0 n z) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : n+q+1=t := by omega
  rw [view_at,maps_d z X rfl,maps_d _ X rfl,view_at,view_at,Pi.sub_apply,
    twist_slot]
  exact congrArg (fun y => y - twist n (z.val X (q+1) (n+q+1) ⟨by omega⟩
    ((P.c X).d q x) 0)) (S.d_zero X _ _)

theorem view_d_succ (i : ℕ) (z : (maps P S.total).X n) :
    S.view P (i+1) (n+1) ((maps P S.total).d n z) =
      (maps P (S.col (i+1))).d n (S.view P (i+1) n z) +
        S.shift P i n (S.view P i n z) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : n+q+1=t := by omega
  change (S.view P (i+1) (n+1) ((maps P S.total).d n z)).val X q (n+q+1) ⟨e⟩ x =
    ((maps P (S.col (i+1))).d n (S.view P (i+1) n z)).val X q (n+q+1) ⟨e⟩ x +
      (S.shift P i n (S.view P i n z)).val X q (n+q+1) ⟨e⟩ x
  rw [view_at,maps_d z X rfl,maps_d _ X rfl,shift_at S P i _ X rfl,
    view_at,view_at,view_at,Pi.sub_apply,twist_slot]
  change S.d X (n+q) (z.val X q (n+q) ⟨rfl⟩ x) (i+1) - _ = _
  rw [d_succ]
  abel

#print axioms view_ext
#print axioms view_d_zero
#print axioms view_d_succ
end Cobar
end
end HigherReconstruction.DiagonalEnriched
