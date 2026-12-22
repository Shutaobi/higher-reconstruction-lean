import HigherReconstruction.DiagonalRightClosure

/-!
# Iterated signed suspensions through ordinary Koszul cones

Moving a shift past the cone of a scalar negates precisely the second
coordinate. Iterating is needed in the comparison with a dual layer.
-/
namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,w} Λ}
    {D E : ModuleR Q}

def Natural.raise (f : Natural D E) : Natural (suspend D) (suspend E) where
  atObj U := {
    app n := (f.atObj U).app (n+1)
    comm n x := by
      change -(E.c U).d (n+1) ((f.atObj U).app (n+1) x) =
        (f.atObj U).app (n+1+1) (-(D.c U).d (n+1) x)
      rw [(f.atObj U).comm,map_neg] }
  natural n q t e g x := f.natural (n+1) q (t+1) (shifted e) g x

def suspensions : ℕ → ModuleR Q → ModuleR Q
  | 0,D => D
  | n+1,D => suspensions n (suspend D)

def Natural.raises {D E : ModuleR Q} (f : Natural D E) : ∀ n, Natural (suspensions n D) (suspensions n E)
  | 0 => f
  | n+1 => Natural.raises f.raise n

theorem Natural.Iso.raises {f : Natural D E} (h : f.Iso) (n : ℕ) : (f.raises n).Iso := by
  induction n generalizing D E with
  | zero => exact h
  | succ n ih => exact ih (f := f.raise) (fun X m => h X (m+1))

def shiftK (D : ModuleR Q) (a : Λ) : Natural (suspend (K D a)) (K (suspend D) a) where
  atObj U := {
    app n := {
      toFun x := (x.1,-x.2)
      map_add' x y := Prod.ext rfl (neg_add x.2 y.2)
      map_smul' c x := Prod.ext rfl (smul_neg c x.2).symm }
    comm n x := by
      apply Prod.ext
      · change -(D.c U).d (n+1) x.1 + a • -x.2 = -((D.c U).d (n+1) x.1 + a • x.2)
        rw [neg_add,smul_neg]
      · change -(-(D.c U).d (n+1+1) (-x.2)) = -(-(-(D.c U).d (n+1+1) x.2))
        rw [map_neg] }
  natural n q t h f x := Prod.ext rfl
    (map_neg (D.act (n+1+1) q (t+1+1) (shifted (shifted h)) f) x.2).symm

theorem shiftK_iso (D : ModuleR Q) (a : Λ) : (shiftK D a).Iso := by
  intro U n
  constructor
  · intro x y h
    change (x.1,-x.2) = (y.1,-y.2) at h
    exact Prod.ext (Prod.mk.inj h).1 (neg_injective (Prod.mk.inj h).2)
  · intro z
    exact ⟨(z.1,-z.2),Prod.ext rfl (neg_neg _)⟩

def shiftPast (D : ModuleR Q) (a : Λ) :
    ∀ n, Natural (suspensions n (K D a)) (K (suspensions n D) a)
  | 0 => Natural.id _
  | n+1 => (shiftPast (suspend D) a n).comp ((shiftK D a).raises n)

theorem shiftPast_iso (D : ModuleR Q) (a : Λ) (n : ℕ) : (shiftPast D a n).Iso := by
  induction n generalizing D with
  | zero => exact fun U m => Function.bijective_id
  | succ n ih =>
    intro U m
    exact (ih (suspend D) U m).comp ((shiftK_iso D a).raises n U m)

theorem Generated.unsuspend {Y D : ModuleR Q} (n : ℕ)
    (h : Generated Y (suspensions n D)) : Generated Y D := by
  induction n generalizing D with
  | zero => exact h
  | succ n ih => exact Generated.unshift (ih (D := suspend D) h)

#print axioms shiftK_iso
#print axioms shiftPast_iso
#print axioms Generated.unsuspend
end
end HigherReconstruction.DiagonalRight
