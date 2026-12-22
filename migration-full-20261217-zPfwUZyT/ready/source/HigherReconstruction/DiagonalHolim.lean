import HigherReconstruction.DiagonalTowerComplex

/-!
# A chain-level product model of holim, with 1−shift (§2)
Products are genuinely unrestricted products in each integer degree.
-/

namespace HigherReconstruction.DiagonalTower
noncomputable section
universe u v

structure Tower (Λ : Type u) [CommRing Λ] where
  stage : ℕ → Cochain.{u,v} Λ
  down : ∀ r, Chain (stage (r+1)) (stage r)

variable {Λ : Type u} [CommRing Λ] {E : Cochain.{u,v} Λ} {T U : Tower.{u,v} Λ}

def Tower.sections (T : Tower.{u,v} Λ) : Cochain.{u,v} Λ where
  X n := ∀ r, (T.stage r).X n
  d n := LinearMap.pi fun r => ((T.stage r).d n).comp (LinearMap.proj r)
  dd _ _ := funext fun r => (T.stage r).dd _ _

def Tower.oneSub (T : Tower.{u,v} Λ) : Chain T.sections T.sections where
  app n := LinearMap.pi fun r => LinearMap.proj r - ((T.down r).app n).comp
    (LinearMap.proj (r+1) : T.sections.X n →ₗ[Λ] (T.stage (r+1)).X n)
  comm n x := by
    funext r
    change (T.stage r).d n (x r - (T.down r).app n (x (r+1))) =
      (T.stage r).d n (x r) - (T.down r).app (n+1) ((T.stage (r+1)).d n (x (r+1)))
    rw [map_sub, (T.down r).comm]

theorem Tower.oneSub_eq (T : Tower.{u,v} Λ) (n : ℤ) (x : T.sections.X n) (r : ℕ) :
    T.oneSub.app n x r = x r - (T.down r).app n (x (r+1)) := rfl

abbrev Tower.holim (T : Tower.{u,v} Λ) := fiber T.oneSub

theorem Tower.oneSub_surjective (T : Tower.{u,v} Λ) (n : ℤ)
    (h : ∀ r, Function.Surjective ((T.down r).app n)) :
    Function.Surjective (T.oneSub.app n) := by
  intro y
  let x : ∀ r, (T.stage r).X n := Nat.rec (motive := fun r => (T.stage r).X n)
    (0 : (T.stage 0).X n) (fun r w => Function.surjInv (h r) (w - y r))
  refine ⟨x, funext fun r => ?_⟩
  rw [T.oneSub_eq]
  change x r - (T.down r).app n (Function.surjInv (h r) (x r - y r)) = y r
  rw [Function.surjInv_eq (h r), sub_sub_cancel]

structure Ladder (T U : Tower.{u,v} Λ) where
  leg : ∀ r, Chain (T.stage r) (U.stage r)
  comm : ∀ r n x, (U.down r).app n ((leg (r+1)).app n x) =
    (leg r).app n ((T.down r).app n x)

def Ladder.product (p : Ladder T U) : Chain T.sections U.sections where
  app n := LinearMap.pi fun r => ((p.leg r).app n).comp (LinearMap.proj r)
  comm _ _ := funext fun r => (p.leg r).comm _ _

theorem Ladder.square (p : Ladder T U) (n : ℤ) (x : T.sections.X n) :
    U.oneSub.app n (p.product.app n x) = p.product.app n (T.oneSub.app n x) := by
  funext r
  change (p.leg r).app n (x r) - (U.down r).app n ((p.leg (r+1)).app n (x (r+1))) =
    (p.leg r).app n (x r - (T.down r).app n (x (r+1)))
  rw [map_sub, p.comm]

theorem Ladder.product_cover (p : Ladder T U) (h : ∀ r, Cover (p.leg r)) : Cover p.product := by
  constructor
  · intro n y
    choose x hx using fun r => (h r).onto n (y r)
    exact ⟨x, funext hx⟩
  · intro n x hx hp
    choose a ha hpa using fun r => (h r).acyclic n (x r) (congrFun hx r) (congrFun hp r)
    exact ⟨a, funext ha, funext hpa⟩

def Ladder.holim (p : Ladder T U) : Chain T.holim U.holim :=
  fiberMap p.product T.oneSub U.oneSub p.square

theorem Ladder.holim_cover (p : Ladder T U) (h : ∀ r, Cover (p.leg r)) : Cover p.holim :=
  fiberMap_cover (p.product_cover h) p.square

structure Aug (E : Cochain.{u,v} Λ) (T : Tower.{u,v} Λ) where
  leg : ∀ r, Chain E (T.stage r)
  compatible : ∀ r n x, (T.down r).app n ((leg (r+1)).app n x) = (leg r).app n x

def Aug.product (a : Aug E T) : Chain E T.sections where
  app n := LinearMap.pi fun r => (a.leg r).app n
  comm _ _ := funext fun r => (a.leg r).comm _ _

theorem Aug.kernel (a : Aug E T) (n : ℤ) (x : E.X n) :
    T.oneSub.app n (a.product.app n x) = 0 := by
  funext r
  change (a.leg r).app n x - (T.down r).app n ((a.leg (r+1)).app n x) = 0
  rw [a.compatible, sub_self]

def Aug.toHolim (a : Aug E T) : Chain (tail E) T.holim :=
  intoFiber a.product T.oneSub a.kernel

theorem Aug.compare (a : Aug E T) (b : Aug E U) (p : Ladder T U)
    (h : ∀ r, Cover (p.leg r))
    (sq : ∀ r n x, (p.leg r).app n ((a.leg r).app n x) = (b.leg r).app n x)
    (hb : Quasi b.toHolim) : Quasi a.toHolim := by
  refine quasi_of_cover_square a.toHolim (p.holim_cover h) hb ?_
  intro n x
  apply Prod.ext
  · exact funext fun r => sq r (n+1) x
  · exact map_zero (p.product.app n)

#print axioms Tower.oneSub_surjective
#print axioms Ladder.holim_cover
#print axioms Aug.compare

end
end HigherReconstruction.DiagonalTower

