import HigherReconstruction.DiagonalPowerReduction

/-!
# Indexed cochain complexes, Koszul cones, and homotopy fibers (§2)
Degrees are integers. tail D renumbers the complex from n+1 (no sign
change); this allows a fiber in degree n+1 to have terms Dⁿ⁺¹ ⊕ Dⁿ.
Quasi gives the two elementwise conditions for an isomorphism on
cohomology in every degree, with the comparison map fixed.
-/

namespace HigherReconstruction.DiagonalTower

noncomputable section
universe u v

structure Cochain (Λ : Type u) [CommRing Λ] where
  X : ℤ → Type v
  [group : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module Λ (X n)]
  d : ∀ n, X n →ₗ[Λ] X (n+1)
  dd : ∀ n x, d (n+1) (d n x) = 0

attribute [instance] Cochain.group Cochain.module

variable {Λ : Type u} [CommRing Λ] {D E F : Cochain.{u,v} Λ}

structure Chain (D E : Cochain.{u,v} Λ) where
  app : ∀ n, D.X n →ₗ[Λ] E.X n
  comm : ∀ n x, E.d n (app n x) = app (n+1) (D.d n x)

def Chain.comp (g : Chain E F) (f : Chain D E) : Chain D F where
  app n := (g.app n).comp (f.app n)
  comm n x := by simp only [LinearMap.comp_apply, g.comm, f.comm]

def Chain.id (D : Cochain.{u,v} Λ) : Chain D D where
  app _ := LinearMap.id
  comm _ _ := rfl

structure Cover (f : Chain D E) : Prop where
  onto : ∀ n, Function.Surjective (f.app n)
  acyclic : ∀ n (x : D.X (n+1)), D.d (n+1) x = 0 → f.app (n+1) x = 0 →
    ∃ a, D.d n a = x ∧ f.app n a = 0

structure Quasi (f : Chain D E) : Prop where
  lift : ∀ n (y : E.X (n+1)), E.d (n+1) y = 0 →
    ∃ x : D.X (n+1), D.d (n+1) x = 0 ∧ ∃ w, f.app (n+1) x + E.d n w = y
  detect : ∀ n (x : D.X (n+1)), D.d (n+1) x = 0 →
    (∃ w, E.d n w = f.app (n+1) x) → ∃ a, D.d n a = x

theorem Cover.quasi {f : Chain D E} (hf : Cover f) : Quasi f := by
  constructor
  · intro n y hy
    obtain ⟨x, hx⟩ := hf.onto (n+1) y
    obtain ⟨w, hw, hfw⟩ := hf.acyclic (n+1) (D.d (n+1) x) (D.dd _ _) (by
      rw [← f.comm, hx, hy])
    exact ⟨x-w, by rw [map_sub, hw, sub_self], 0, by rw [map_sub, hfw, hx, sub_zero, map_zero, add_zero]⟩
  · rintro n x hx ⟨w, hw⟩
    obtain ⟨z, hz⟩ := hf.onto n w
    obtain ⟨a, ha, _⟩ := hf.acyclic n (x - D.d n z)
      (by rw [map_sub, D.dd, hx, sub_zero])
      (by rw [map_sub, ← f.comm, hz, hw, sub_self])
    exact ⟨a+z, by rw [map_add, ha, sub_add_cancel]⟩

theorem quasi_of_cover_square (g : Chain D E) {p : Chain E F} (hp : Cover p)
    {h : Chain D F} (hh : Quasi h)
    (square : ∀ n x, p.app n (g.app n x) = h.app n x) : Quasi g := by
  constructor
  · intro n y hy
    obtain ⟨x, hx, w, hw⟩ := hh.lift n (p.app (n+1) y) (by rw [p.comm, hy, map_zero])
    obtain ⟨a, ha⟩ := hp.onto n w
    obtain ⟨b, hb, _⟩ := hp.acyclic n (y - (g.app (n+1) x + E.d n a))
      (by rw [map_sub, map_add, g.comm, hx, map_zero, E.dd, hy, zero_add, sub_zero])
      (by rw [map_sub, map_add, square, ← p.comm, ha, hw, sub_self])
    refine ⟨x, hx, a+b, ?_⟩
    rw [map_add, hb, ← add_assoc, add_sub_cancel]
  · rintro n x hx ⟨w, hw⟩
    exact hh.detect n x hx ⟨p.app n w, by rw [p.comm, hw, square]⟩

def tail (D : Cochain.{u,v} Λ) : Cochain.{u,v} Λ where
  X n := D.X (n+1)
  d n := D.d (n+1)
  dd n := D.dd (n+1)

def cone (D : Cochain.{u,v} Λ) (a : Λ) : Cochain.{u,v} Λ where
  X n := D.X n × D.X (n+1)
  d n := ((D.d n).comp (LinearMap.fst _ _ _) + a • LinearMap.snd _ _ _).prod
    (-((D.d (n+1)).comp (LinearMap.snd _ _ _)))
  dd n x := by
    apply Prod.ext
    · change D.d (n+1) (D.d n x.1 + a • x.2) + a • (-D.d (n+1) x.2) = 0
      rw [map_add, D.dd, map_smul, smul_neg, zero_add, add_neg_cancel]
    · change -D.d (n+1+1) (-D.d (n+1) x.2) = 0
      rw [map_neg, D.dd, neg_zero, neg_zero]

def coneMap (f : Chain D E) (b a c : Λ) (h : b = a*c) : Chain (cone D b) (cone E a) where
  app n := ((f.app n).comp (LinearMap.fst _ _ _)).prod
    (c • ((f.app (n+1)).comp (LinearMap.snd _ _ _)))
  comm n x := by
    apply Prod.ext
    · change E.d n (f.app n x.1) + a • (c • f.app (n+1) x.2) =
        f.app (n+1) (D.d n x.1 + b • x.2)
      rw [map_add, map_smul, f.comm, ← mul_smul, h]
    · change -E.d (n+1) (c • f.app (n+1) x.2) = c • f.app (n+1+1) (-D.d (n+1) x.2)
      rw [map_smul, map_neg, f.comm, smul_neg]

def fiber (f : Chain D D) : Cochain.{u,v} Λ where
  X n := D.X (n+1) × D.X n
  d n := ((D.d (n+1)).comp (LinearMap.fst _ _ _)).prod
    ((f.app (n+1)).comp (LinearMap.fst _ _ _) - (D.d n).comp (LinearMap.snd _ _ _))
  dd n x := by
    apply Prod.ext
    · exact D.dd _ _
    · change f.app (n+1+1) (D.d (n+1) x.1) -
        D.d (n+1) (f.app (n+1) x.1 - D.d n x.2) = 0
      rw [map_sub, f.comm, D.dd, sub_zero, sub_self]

variable {f : Chain D D} {g : Chain E E}

def fiberMap (p : Chain D E) (f : Chain D D) (g : Chain E E)
    (sq : ∀ n x, g.app n (p.app n x) = p.app n (f.app n x)) :
    Chain (fiber f) (fiber g) where
  app n := ((p.app (n+1)).comp (LinearMap.fst _ _ _)).prod ((p.app n).comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · exact p.comm _ _
    · change g.app (n+1) (p.app (n+1) x.1) - E.d n (p.app n x.2) =
        p.app (n+1) (f.app (n+1) x.1 - D.d n x.2)
      rw [sq, p.comm, map_sub]

theorem fiberMap_cover {p : Chain D E} (hp : Cover p)
    (sq : ∀ n x, g.app n (p.app n x) = p.app n (f.app n x)) :
    Cover (fiberMap p f g sq) := by
  constructor
  · intro n z
    obtain ⟨x, hx⟩ := hp.onto (n+1) z.1
    obtain ⟨y, hy⟩ := hp.onto n z.2
    exact ⟨(x,y), Prod.ext hx hy⟩
  · intro n z hz hzero
    have hx : D.d (n+1+1) z.1 = 0 := congrArg Prod.fst hz
    have he : f.app (n+1+1) z.1 - D.d (n+1) z.2 = 0 := congrArg Prod.snd hz
    have hpx : p.app (n+1+1) z.1 = 0 := congrArg Prod.fst hzero
    have hpy : p.app (n+1) z.2 = 0 := congrArg Prod.snd hzero
    obtain ⟨a, ha, hpa⟩ := hp.acyclic (n+1) z.1 hx hpx
    obtain ⟨b, hb, hpb⟩ := hp.acyclic n (f.app (n+1) a - z.2)
      (by rw [map_sub, f.comm, ha, he])
      (by rw [map_sub, ← sq, hpa, map_zero, hpy, sub_zero])
    refine ⟨(a,b), Prod.ext ha ?_, Prod.ext hpa hpb⟩
    change f.app (n+1) a - D.d n b = z.2
    rw [hb, sub_sub_cancel]

def intoFiber (e : Chain E D) (f : Chain D D) (h : ∀ n x, f.app n (e.app n x) = 0) :
    Chain (tail E) (fiber f) where
  app n := (e.app (n+1)).prod 0
  comm n x := by
    apply Prod.ext
    · exact e.comm _ _
    · change f.app (n+1) (e.app (n+1) x) - D.d n 0 = 0
      rw [h, map_zero, sub_zero]

theorem intoFiber_quasi (e : Chain E D) (f : Chain D D) (h : ∀ n x, f.app n (e.app n x) = 0)
    (inj : ∀ n, Function.Injective (e.app n))
    (glue : ∀ n x, f.app n x = 0 → ∃ y, e.app n y = x)
    (onto : ∀ n, Function.Surjective (f.app n)) : Quasi (intoFiber e f h) := by
  constructor
  · intro n z hz
    have hx : D.d (n+1+1) z.1 = 0 := congrArg Prod.fst hz
    have he : f.app (n+1+1) z.1 - D.d (n+1) z.2 = 0 := congrArg Prod.snd hz
    obtain ⟨a, ha⟩ := onto (n+1) z.2
    obtain ⟨y, hy⟩ := glue (n+1+1) (z.1 - D.d (n+1) a) (by
      rw [map_sub, ← f.comm, ha, he])
    refine ⟨y, ?_, (a,0), Prod.ext ?_ ?_⟩
    · apply inj (n+1+1+1)
      change e.app _ (E.d (n+1+1) y) = e.app _ 0
      rw [← e.comm, hy, map_sub, hx, D.dd, sub_zero, map_zero]
    · change e.app (n+1+1) y + D.d (n+1) a = z.1
      rw [hy, sub_add_cancel]
    · change 0 + (f.app (n+1) a - D.d n 0) = z.2
      rw [ha, map_zero, sub_zero, zero_add]
  · rintro n x _ ⟨w, hw⟩
    have hx : D.d (n+1) w.1 = e.app (n+1+1) x := congrArg Prod.fst hw
    have he : f.app (n+1) w.1 - D.d n w.2 = 0 := congrArg Prod.snd hw
    obtain ⟨a, ha⟩ := onto n w.2
    obtain ⟨y, hy⟩ := glue (n+1) (w.1 - D.d n a) (by rw [map_sub, ← f.comm, ha, he])
    refine ⟨y, inj (n+1+1) ?_⟩
    change e.app _ (E.d (n+1) y) = e.app _ x
    rw [← e.comm, hy, map_sub, D.dd, hx, sub_zero]

#print axioms Cover.quasi
#print axioms fiberMap_cover
#print axioms intoFiber_quasi

end
end HigherReconstruction.DiagonalTower

