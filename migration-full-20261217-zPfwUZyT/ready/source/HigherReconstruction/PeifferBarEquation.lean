import HigherReconstruction.PeifferBarOdd

/-! # The ternary identity of an actual isomorphism, in target coordinates -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open TwoTerm
open HigherReconstruction.HHPrimitive.Rebase
namespace Fixed
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {x : a.cycles} {y : b.cycles}
  {P : Chart k A M} {Q : Chart k B N} {φ : A ≃ₐ[k] B}
  (e : Iso φ (source P a x) (source Q b y))


def G : A →ₗ[k] A →ₗ[k] N :=
  ((Decode.second P Q e.f).compl₁₂ (LinearMap.inl k A M) (LinearMap.inl k A M)).compr₂
    (LinearMap.snd k B N)

theorem G_apply (r s : A) : G e r s = (Decode.second P Q e.f (r,0) (s,0)).2 := rfl

theorem G_base (i j : P.E) : G e (P.e i) (P.e j) = (Q.ev (e.f [.inl i,.inl j])).2 := by
  rw [G_apply,← P.elt_left,← P.elt_left,Decode.second_base]

theorem G_left : G e 1 = 0 := by
  apply P.e.ext
  intro i
  have h : e.f [P.u,.inl i] = 0 := e.st.higher _ (by exact List.mem_cons_self) (by simp)
  rw [← P.unit,G_base]
  change (Q.ev (e.f [P.u,.inl i])).2 = 0
  rw [h,map_zero,Prod.snd_zero]

theorem G_right : (G e).flip 1 = 0 := by
  apply P.e.ext
  intro i
  have h : e.f [.inl i,P.u] = 0 := e.st.higher _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  rw [← P.unit,LinearMap.flip_apply,G_base]
  change (Q.ev (e.f [.inl i,P.u])).2 = 0
  rw [h,map_zero,Prod.snd_zero]

def targetPair (r s : B) : N := G e (φ.symm r) (φ.symm s)

theorem normalPair : FixedPhi.Normal2 k (targetPair e) where
  add1 _ _ _ := by simp [targetPair]
  add2 _ _ _ := by simp [targetPair]
  smul1 _ _ _ := by simp [targetPair]
  smul2 _ _ _ := by simp [targetPair]
  one1 _ := by simp [targetPair,G_left]
  one2 r := by simpa [targetPair] using LinearMap.congr_fun (G_right e) (φ.symm r)

theorem pushClosed {g : A → A → A → M} (hg : a.Cycle g) :
    b.Cycle ((unaryWitness e).push3 g) := by
  constructor <;> intros <;>
    try simp only [FixedPhi.CoefficientEquiv.push3, map_add, map_one, map_zero, map_smul,
      hg.add1, hg.add2, hg.add3, hg.smul1, hg.smul2, hg.smul3,
      hg.one1, hg.one2, hg.one3, linearWitness]
  rw [← (unaryWitness e).push_d3]
  simp only [FixedPhi.CoefficientEquiv.push4, hg.closed, map_zero]

theorem on_letters (i j l : P.E) :
    FixedPhi.d2 b.left b.right (targetPair e) (φ (P.e i)) (φ (P.e j)) (φ (P.e l)) =
      (unaryWitness e).push3 x.val (φ (P.e i)) (φ (P.e j)) (φ (P.e l)) -
        y.val (φ (P.e i)) (φ (P.e j)) (φ (P.e l)) := by
  have eq := bars e [.inl i,.inl j,.inl l]
  rw [Coeff.expand₃,Coeff.insert₃,P.elt_left,P.elt_left,P.elt_left,
    Decode.low_even,Decode.low_even,low_c,low_c] at eq
  have tw : twist (k:=k) (P.e i,(0:M)) = -(P.e i,0) := by simp [twist_apply]
  have z₁ := Decode.second_odd P Q e.f e.gr (.inl i) (.inl j)
  have z₂ := Decode.second_odd P Q e.f e.gr (.inl j) (.inl l)
  rw [P.elt_left,P.elt_left] at z₁ z₂
  have am : (low a x).a = 0 := rfl
  have bm : (low b y).a = 0 := rfl
  simp only [Decode.coeff,am,bm,LinearMap.zero_apply,tw,map_neg,LinearMap.neg_apply,
    map_zero,zero_add,add_zero,neg_neg,neg_zero,tri_apply,ternary] at eq
  have h := congrArg Prod.snd eq
  simp only [first_pair,Prod.snd_add,Prod.snd_neg,low_b,product_apply,twist_apply,
    z₁,z₂,map_zero,neg_zero,zero_add,add_zero,map_neg,
    LinearMap.neg_apply,← G_apply] at h
  let r := P.e i
  let s := P.e j
  let t := P.e l
  change -y.val (φ r) (φ s) (φ t) + b.R (G e r s) (φ t) + -b.L (φ r) (G e s t) =
      -(G e (r*s) t) + -(oddLinear e (x.val r s t)) + G e r (s*t) at h
  simp only [FixedPhi.d2, FixedPhi.Actions.left, FixedPhi.Actions.right,targetPair,
    FixedPhi.CoefficientEquiv.push3, map_mul, AlgEquiv.symm_apply_apply]
  change b.L (φ r) (G e s t) - G e (r*s) t + G e r (s*t) - b.R (G e r s) (φ t) =
      oddLinear e (x.val r s t) - y.val (φ r) (φ s) (φ t)
  calc
    _ = -(-y.val (φ r) (φ s) (φ t) + b.R (G e r s) (φ t) + -b.L (φ r) (G e s t)) -
      G e (r*s) t + G e r (s*t) - y.val (φ r) (φ s) (φ t) := by abel
    _ = _ := by rw [h]; abel

theorem ternary_law :
    FixedPhi.d2 b.left b.right (targetPair e) = (unaryWitness e).push3 x.val - y.val := by
  let U : Chart k B N :=
    ⟨P.E,Q.L,P.e.map φ.toLinearEquiv,Q.l,P.one,by simp [P.unit]⟩
  let z : b.cycles := ⟨_,b.boundary_cycle (normalPair e)⟩
  let z' : b.cycles := ⟨_,pushClosed e x.property⟩
  have hz : z = z' - y := by
    apply Decode.cycle_ext U
    intro i j l
    exact on_letters e i j l
  exact congrArg Subtype.val hz

def ofIso : FixedPhi.FirstIso x y where
  h0 := φ
  unary := unaryWitness e
  kcomm := linearWitness e
  binary := targetPair e
  normal := normalPair e
  arity3 := ternary_law e

#print axioms normalPair
#print axioms ternary_law
#print axioms ofIso
end Fixed
end HigherReconstruction.PeifferBar

