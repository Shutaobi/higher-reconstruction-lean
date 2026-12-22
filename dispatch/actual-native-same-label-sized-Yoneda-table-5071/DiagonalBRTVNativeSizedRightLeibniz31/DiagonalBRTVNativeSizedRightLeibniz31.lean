import HigherReconstruction.DiagonalBRTVNativeSizedRightComposition31

/-! Same frozen proofs, now without a small object universe.


# Signed Leibniz and units in the actual dg mapping complexes
-/
namespace HigherReconstruction.DiagonalNativeSizedRight31
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,v} Λ}
    {M N P : ModuleR Q}
variable {n m t : ℤ}

theorem twist_val (b : ℤ) (f : (maps M N).X n)
    (X : Q.Obj) {q z : ℤ} (e : n+q=z) (x : (M.c X).X q) :
    (twist b f).val X q z ⟨e⟩ x = twist b (f.val X q z ⟨e⟩ x) := by
  unfold twist
  split <;> rfl

theorem times_d (e : n+m=t) (f : (maps N P).X n) (g : (maps M N).X m) :
    (maps M P).d t (times e f g) =
      times (shifted e) ((maps N P).d n f) g +
      twist n (times (show n+(m+1)=t+1 by omega) f ((maps M N).d m g)) := by
  apply graded_ext
  intro X q s h x
  obtain ⟨rfl⟩ : t+q+1=s := by omega
  change ((maps M P).d t (times e f g)).val X q (t+q+1) ⟨h⟩ x =
    (times (shifted e) ((maps N P).d n f) g).val X q (t+q+1) ⟨h⟩ x +
    (twist n (times (show n+(m+1)=t+1 by omega) f ((maps M N).d m g))).val X q (t+q+1) ⟨h⟩ x
  rw [maps_d _ X rfl,twist_val,times_at e _ _ _ _ rfl,
    times_at e _ _ _ _ (show m+(q+1)=m+q+1 by omega),
    times_at (shifted e) _ _ _ _ rfl,
    times_at _ _ _ _ _ (show m+1+q=m+q+1 by omega),
    maps_d f X (show n+(m+q)=t+q by omega),maps_d g X rfl,map_sub,twist_map]
  subst t
  rw [twist_sum]
  unfold twist
  split <;> split <;> abel

theorem twist_zero {G : Type*} [AddCommGroup G] (n : ℤ) : twist n (0 : G) = 0 := by
  unfold twist
  split <;> simp

theorem times_closed (e : n+m=t) {f : (maps N P).X n} {g : (maps M N).X m}
    (hf : (maps N P).d n f = 0) (hg : (maps M N).d m g = 0) :
    (maps M P).d t (times e f g) = 0 := by
  rw [times_d,hf,hg,zero_times,times_zero,twist_zero,zero_add]

def closedMap (i : Natural M N) : (maps M N).X 0 :=
  ⟨fun X q t e => by
    have h := e.down
    obtain ⟨rfl⟩ : q=t := by omega
    exact (i.atObj X).app q,by
      intro X Y q r s t m a b c e g x
      obtain ⟨rfl⟩ : q=t := by omega
      obtain ⟨rfl⟩ : s=m := by omega
      exact i.natural q r s a g x⟩

theorem closed_d (i : Natural M N) : (maps M N).d 0 (closedMap i) = 0 := by
  apply graded_ext
  intro X q s h x
  obtain ⟨rfl⟩ : q+1=s := by omega
  rw [maps_d _ X (zero_add q)]
  exact sub_eq_zero.mpr ((i.atObj X).comm q x)

theorem before_eq (i : Natural M N) (f : (maps N P).X n) :
    (before i P).app n f = times (add_zero n) f (closedMap i) := by
  apply graded_ext
  intro X q s e x
  rw [times_at _ _ _ _ _ (zero_add q)]
  rfl

def one (M : ModuleR Q) := closedMap (Natural.id M)

theorem times_one (f : (maps M N).X n) : times (add_zero n) f (one M) = f :=
  (before_eq (Natural.id M) f).symm

theorem one_times (f : (maps M N).X n) : times (zero_add n) (one N) f = f := by
  apply graded_ext
  intro X q s e x
  rw [times_at _ _ _ _ _ (show n+q=s by omega)]
  rfl

#print axioms times_d
#print axioms times_closed
#print axioms closed_d
#print axioms before_eq
#print axioms one_times
end
end HigherReconstruction.DiagonalNativeSizedRight31
