import HigherReconstruction.DiagonalHolim

/-!
# Re-present a tower by actual submodules of a common ambient module

The degrees, differential, transition maps, augmentation and induced
quasi-isomorphism are tracked explicitly. This will be applied to the
spaces of linear maps from a dual Koszul source, not arbitrary groups.
-/

namespace HigherReconstruction.DiagonalTower
noncomputable section
universe u v
variable {Λ : Type u} [CommRing Λ]
    {D E F : Cochain.{u,v} Λ} {T U : Tower.{u,v} Λ}

theorem Quasi.comp {f : Chain D E} {g : Chain E F} (hg : Quasi g) (hf : Quasi f) :
    Quasi (g.comp f) := by
  constructor
  · intro n z hz
    obtain ⟨y,hy,a,ha⟩ := hg.lift n z hz
    obtain ⟨x,hx,b,hb⟩ := hf.lift n y hy
    refine ⟨x,hx,g.app n b + a,?_⟩
    rw [map_add, g.comm, ← add_assoc]
    change g.app _ (f.app _ x) + _ + _ = _
    rw [← map_add, hb, ha]
  · intro n x hx hw
    exact hf.detect n x hx (hg.detect n (f.app (n+1) x) (by rw [f.comm, hx, map_zero]) hw)

def Aug.via (a : Aug E T) (p : Ladder T U) : Aug E U where
  leg r := (p.leg r).comp (a.leg r)
  compatible r n x := by
    simp only [Chain.comp, LinearMap.comp_apply, p.comm, a.compatible]

theorem Aug.via_quasi (a : Aug E T) (p : Ladder T U)
    (h : ∀ r, Cover (p.leg r)) (ha : Quasi a.toHolim) : Quasi (a.via p).toHolim := by
  have he (n : ℤ) (x : (tail E).X n) :
      (p.holim.comp a.toHolim).app n x = (a.via p).toHolim.app n x :=
    Prod.ext rfl (map_zero (p.product.app n))
  have hn := (p.holim_cover h).quasi.comp ha
  constructor
  · intro n z hz
    obtain ⟨x,hx,w,hw⟩ := hn.lift n z hz
    exact ⟨x,hx,w,by rw [← he, hw]⟩
  · intro n x hx hw
    exact hn.detect n x hx (by rw [he]; exact hw)

namespace Transport
variable {M : Type v} [AddCommGroup M] [Module Λ M]
    (p : ∀ r n, (T.stage r).X n →ₗ[Λ] M)
    (h : ∀ r n, Function.Injective (p r n))

def iso (r : ℕ) (n : ℤ) := LinearEquiv.ofInjective (p r n) (h r n)

def stage (r : ℕ) : Cochain.{u,v} Λ where
  X n := LinearMap.range (p r n)
  d n := (iso p h r (n+1)).toLinearMap.comp
    (((T.stage r).d n).comp (iso p h r n).symm.toLinearMap)
  dd n x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      (T.stage r).dd, map_zero]

theorem d_iso (r : ℕ) (n : ℤ) (x : (T.stage r).X n) :
    (stage p h r).d n (iso p h r n x) = iso p h r (n+1) ((T.stage r).d n x) := by
  change iso p h r _ ((T.stage r).d n ((iso p h r n).symm (iso p h r n x))) = _
  rw [LinearEquiv.symm_apply_apply]

def down (r : ℕ) : Chain (stage p h (r+1)) (stage p h r) where
  app n := (iso p h r n).toLinearMap.comp
    (((T.down r).app n).comp (iso p h (r+1) n).symm.toLinearMap)
  comm n x := by
    obtain ⟨y, rfl⟩ := (iso p h (r+1) n).surjective x
    rw [d_iso]
    change (stage p h r).d n (iso p h r n ((T.down r).app n
      ((iso p h (r+1) n).symm (iso p h (r+1) n y)))) =
      iso p h r (n+1) ((T.down r).app (n+1) ((iso p h (r+1) (n+1)).symm
        (iso p h (r+1) (n+1) ((T.stage (r+1)).d n y))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, d_iso, (T.down r).comm]

def tower : Tower.{u,v} Λ where
  stage := stage p h
  down := down p h

def ladder : Ladder T (tower p h) where
  leg r := { app := fun n => (iso p h r n).toLinearMap, comm := d_iso p h r }
  comm r n x := by
    change iso p h r n ((T.down r).app n ((iso p h (r+1) n).symm (iso p h (r+1) n x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

theorem cover (r : ℕ) : Cover ((ladder p h).leg r) := by
  refine ⟨fun n => (iso p h r n).surjective, ?_⟩
  intro n x _ hx
  have he : x = 0 := (iso p h r (n+1)).injective (hx.trans (map_zero _).symm)
  exact ⟨0,by rw [map_zero, he],map_zero _⟩

theorem down_iso (r : ℕ) (n : ℤ) (x : (T.stage (r+1)).X n) :
    ((tower p h).down r).app n (iso p h (r+1) n x) = iso p h r n ((T.down r).app n x) :=
  (ladder p h).comm r n x

end Transport

#print axioms Aug.via_quasi
#print axioms Transport.cover

end
end HigherReconstruction.DiagonalTower

