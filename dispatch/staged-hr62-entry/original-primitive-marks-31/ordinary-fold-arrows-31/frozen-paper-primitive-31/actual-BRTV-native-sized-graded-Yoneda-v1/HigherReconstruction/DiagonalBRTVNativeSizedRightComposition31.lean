import HigherReconstruction.DiagonalBRTVNativeSizedRightPre31

/-! Same frozen proofs, now without a small object universe.


# Composition in the mapping complexes

Intermediate degrees can be written with different parentheses; `times_at`
records this coherence without quotienting the actual S₀-linear maps.
-/
namespace HigherReconstruction.DiagonalNativeSizedRight31
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,v} Λ}
    {M N P : ModuleR Q}
variable {W : ModuleR Q} {n m t : ℤ}

def times (e : n+m=t) (f : (maps N P).X n) (g : (maps M N).X m) :
    (maps M P).X t :=
  ⟨fun X q b h =>
    (f.val X (m+q) b ⟨by have := h.down; omega⟩).comp (g.val X q (m+q) ⟨rfl⟩),by
    intro X Y q r s a b h j k h' u x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      g.property h rfl rfl (by omega)]
    exact f.property (show m+q+r=m+s by omega) (show n+(m+q)=a by omega)
      (show n+(m+s)=b by omega) h' u _⟩

theorem times_at (e : n+m=t) (f : (maps N P).X n) (g : (maps M N).X m)
    (X : Q.Obj) {q b a : ℤ} (h : t+q=b) (k : m+q=a) (x : (M.c X).X q) :
    (times e f g).val X q b ⟨h⟩ x =
      f.val X a b ⟨by omega⟩ (g.val X q a ⟨k⟩ x) := by
  subst a
  rfl

theorem times_assoc {j k u : ℤ} (a : n+m=t) (b : t+j=u) (c : m+j=k) (d : n+k=u)
    (f : (maps N P).X n) (g : (maps M N).X m) (h : (maps W M).X j) :
    times b (times a f g) h = times d f (times c g h) := by
  apply graded_ext
  intro X q z e x
  rw [times_at b _ _ _ _ rfl,times_at a _ _ _ _ rfl,
    times_at d _ _ _ _ (show k+q=m+(j+q) by omega),times_at c _ _ _ _ rfl]

theorem times_add (e : n+m=t) (f : (maps N P).X n) (g h : (maps M N).X m) :
    times e f (g+h) = times e f g + times e f h := by
  apply graded_ext
  intro X q a b x
  exact map_add (f.val X (m+q) a ⟨by omega⟩) _ _

theorem times_sub (e : n+m=t) (f : (maps N P).X n) (g h : (maps M N).X m) :
    times e f (g-h) = times e f g - times e f h := by
  apply graded_ext
  intro X q a b x
  exact map_sub (f.val X (m+q) a ⟨by omega⟩) _ _

theorem sub_times (e : n+m=t) (f g : (maps N P).X n) (h : (maps M N).X m) :
    times e (f-g) h = times e f h - times e g h := rfl

theorem times_zero (e : n+m=t) (f : (maps N P).X n) :
    times e f (0 : (maps M N).X m) = 0 := by
  apply graded_ext
  intro X q a b x
  exact map_zero (f.val X (m+q) a ⟨by omega⟩)

theorem zero_times (e : n+m=t) (g : (maps M N).X m) :
    times e (0 : (maps N P).X n) g = 0 := rfl

#print axioms times_assoc
#print axioms times_sub
end
end HigherReconstruction.DiagonalNativeSizedRight31
