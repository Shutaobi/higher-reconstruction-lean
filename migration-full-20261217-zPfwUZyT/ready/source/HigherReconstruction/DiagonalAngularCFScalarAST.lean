import HigherReconstruction.HHAngularCFDictionary
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
open HigherReconstruction HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarCoderivation HigherReconstruction.BarTriangular
namespace Scalar
variable {k h S : Type} [Field k] [Field h]
variable (f : k →+* h)

abbrev sparse {X : Type} := Finsupp.mapRange.addMonoidHom (α:=X) f.toAddMonoidHom

theorem sparse_smul {X : Type} (a : k) (x : X →₀ k) : sparse f (a • x) = f a • sparse f x := by
  ext i
  change f (a*x i) = f a * f (x i)
  exact map_mul f _ _

theorem sign_map (n : ℤ) : f (koszulSign k n) = koszulSign h n := by
  unfold koszulSign
  split <;> simp

theorem sparse_linearCombination {X Y : Type} (v : X → Y →₀ k) (x : X →₀ k) :
    sparse f (Finsupp.linearCombination k v x) =
      Finsupp.linearCombination h (fun j => sparse f (v j)) (sparse f x) := by
  simp only [Finsupp.linearCombination_apply]
  change _ = (Finsupp.mapRange f (map_zero f) x).sum _
  rw [Finsupp.sum_mapRange_index (fun j => zero_smul h (sparse f (v j)))]
  unfold Finsupp.sum
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => sparse_smul f _ _

theorem sparse_sum {X : Type} (l : List (X →₀ k)) :
    sparse f l.sum = (l.map (sparse f)).sum := by
  induction l with
  | nil => simp
  | cons a l il => rw [List.sum_cons,map_add,il,List.map_cons,List.sum_cons]

variable (g : S → ℤ)
def co (x : Taylor.Co k S) : Taylor.Co h S := fun w => sparse f (x w)

theorem brace_map (q : ℤ) (a b : Taylor.Co k S) :
    co f (ordinaryBrace g q a b) = ordinaryBrace g q (co f a) (co f b) := by
  funext w
  simp only [co,ordinaryBrace,sparse_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  change sparse f (_ • _) = _
  rw [sparse_smul,sign_map,sparse_linearCombination]

theorem Q₂_map (p q : ℤ) (a b : Taylor.Co k S) :
    co f (Q₂ g p q a b) = Q₂ g p q (co f a) (co f b) := by
  have hs (t : k) (x : Taylor.Co k S) : co f (t • x) = f t • co f x :=
    funext fun w => sparse_smul f t (x w)
  have hd (x y : Taylor.Co k S) : co f (x-y) = co f x-co f y :=
    funext fun w => map_sub (sparse f) (x w) (y w)
  simp only [Q₂,gersten,hs,hd,sign_map,brace_map]

variable {T : Type} (e : S ≃ T)
abbrev changeBasis (x : S →₀ k) : T →₀ h :=
  Finsupp.domLCongr (R:=h) (M:=h) e (sparse f x)

theorem changeBasis_smul (a : k) (x : S →₀ k) :
    changeBasis f e (a • x) = f a • changeBasis f e x := by
  rw [changeBasis,sparse_smul,map_smul]

theorem changeBasis_list (l : List (S →₀ k)) :
    changeBasis f e l.sum = (l.map (changeBasis f e)).sum := by
  induction l with
  | nil => simp
  | cons a l il => rw [List.sum_cons,List.map_cons,List.sum_cons,changeBasis,map_add,map_add,← changeBasis,← changeBasis,il]

theorem changeBasis_combination (v : S → S →₀ k) (v' : T → T →₀ h)
    (H : ∀ i, v' (e i) = changeBasis f e (v i)) (x : S →₀ k) :
    changeBasis f e (Finsupp.linearCombination k v x) =
      Finsupp.linearCombination h v' (changeBasis f e x) := by
  simp only [Finsupp.linearCombination_apply]
  change _ = (Finsupp.equivMapDomain e (Finsupp.mapRange f (map_zero f) x)).sum _
  rw [Finsupp.sum_equivMapDomain,Finsupp.sum_mapRange_index (fun j => zero_smul h (v' (e j)))]
  unfold Finsupp.sum changeBasis
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    change changeBasis f e (x i • v i) = f (x i) • v' (e i)
    rw [H,changeBasis_smul]

def Lift (a : Taylor.Co k S) (a' : Taylor.Co h T) : Prop :=
  ∀ w : List S, a' (w.map e) = changeBasis f e (a w)

variable {g} {g' : T → ℤ}

theorem degree_map (he : ∀ i, g' (e i) = g i) (w : List S) :
    degree g' (w.map e) = degree g w := by
  induction w with
  | nil => rfl
  | cons a l il =>
    simp only [List.map_cons,degree,List.sum_cons,he] at *
    rw [il]

theorem brace_lift (he : ∀ i, g' (e i) = g i) (q : ℤ)
    {a b : Taylor.Co k S} {a' b' : Taylor.Co h T}
    (ha : Lift f e a a') (hb : Lift f e b b') :
    Lift f e (ordinaryBrace g q a b) (ordinaryBrace g' q a' b') := by
  intro w
  simp only [ordinaryBrace,Taylor.cuts_map,List.map_map,changeBasis_list]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  rw [changeBasis_smul,sign_map]
  simp only [bullet,List.length_map,degree_map e he]
  apply congrArg (_ • ·)
  rw [hb]
  symm
  apply changeBasis_combination
  intro i
  simpa only [List.map_append,List.map_cons] using ha (c.1 ++ i::c.2.2)

theorem Q₂_lift (he : ∀ i, g' (e i) = g i) (p q : ℤ)
    {a b : Taylor.Co k S} {a' b' : Taylor.Co h T}
    (ha : Lift f e a a') (hb : Lift f e b b') :
    Lift f e (Q₂ g p q a b) (Q₂ g' p q a' b') := by
  intro w
  simp only [Q₂,gersten,Pi.smul_apply,Pi.sub_apply,brace_lift f e he q ha hb w,
    brace_lift f e he p hb ha w,changeBasis_smul,sign_map]
  have hs (x y : S →₀ k) : changeBasis f e (x-y) = changeBasis f e x - changeBasis f e y := by
    unfold changeBasis
    rw [map_sub,map_sub]
  rw [hs,changeBasis_smul,sign_map]

open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {P : Palette k I} {Q : Palette h I}
variable (a : E P ≃ E Q)
variable {L : Grid.Table P} {R : Grid.Table Q}
open Weight (Key)

theorem changeBasis_sum {J : Type} (F : J → S →₀ k) (l : Finset J) :
    changeBasis f e (∑ i ∈ l, F i) = ∑ i ∈ l, changeBasis f e (F i) := by
  unfold changeBasis
  rw [map_sum,map_sum]

theorem post_lift [CharZero k] [CharZero h] (ha : ∀ i, susp Q (a i) = susp P i)
    (hL : ∀ js, Lift f a (L js) (R js)) (j : Fin n → Key I) :
    Lift f a (post L j) (post R j) := by
  intro w
  simp only [post,Grid.Sym.orderedFaces,Pi.smul_apply,Finset.sum_apply,changeBasis_smul,
    changeBasis_sum,map_inv₀,map_ofNat,Grid.Sym.orientation]
  simp only [show ∀ z, f (Weight.χ k z) = Weight.χ h z from sign_map f]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [Q₂_lift f a ha _ _ (hL _) (hL _) w]

theorem support_lift [CharZero k] [CharZero h] {B : Binary k I} {C : Binary h I} {o : Weight.Labels I}
    (hB : Matches o B) (hC : Matches o C)
    (H : ∀ i j t, C i j t = f (B i j t)) (i j : Key I) :
    support B i j = support C i j := by
  ext t
  rw [support_iff hB,support_iff hC,H,map_ne_zero]

theorem pre_lift [CharZero k] [CharZero h] {B : Binary k I} {C : Binary h I} {o : Weight.Labels I}
    (hB : Matches o B) (hC : Matches o C)
    (H : ∀ i j t, C i j t = f (B i j t))
    (hL : ∀ js, Lift f a (L js) (R js)) (j : Fin n → Key I) :
    Lift f a (pre L B j) (pre R C j) := by
  intro w
  simp only [pre,Pi.smul_apply,Finset.sum_apply,changeBasis_sum,changeBasis_smul,
    show ∀ z, f (Weight.χ k z) = Weight.χ h z from sign_map f,
    support_lift f hB hC H,H,show ∀ js, R js (w.map a) = changeBasis f a (L js w) from fun js => hL js w]

theorem seven_lift [CharZero k] [CharZero h]
    {B : Binary k I} {C : Binary h I} {o : Weight.Labels I}
    (hB : Matches o B) (hC : Matches o C) (H : ∀ i j t, C i j t = f (B i j t))
    (ha : ∀ i, susp Q (a i) = susp P i) (ht : ∀ i, (a i).2 = i.2)
    (hL : ∀ js, Lift f a (L js) (R js)) (h : Seven B L) :
    Seven C R := by
  intro n hn j hj w hw
  let v := w.map a.symm
  have d : v.map a = w := by simp [v,List.map_map,Function.comp_def]
  have g : ∀ x ∈ v, 0 ≤ x.2 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [← ht (a.symm y),a.apply_symm_apply]
    exact hw y hy
  rw [← d,post_lift f a ha hL j v,pre_lift f a hB hC H hL j v,h hn j hj v g]

#print axioms post_lift
#print axioms support_lift
#print axioms pre_lift
#print axioms seven_lift

#print axioms changeBasis_smul
#print axioms changeBasis_list
#print axioms changeBasis_combination
#print axioms degree_map
#print axioms brace_lift
#print axioms Q₂_lift

#print axioms sparse_smul
#print axioms sign_map
#print axioms sparse_linearCombination
#print axioms sparse_sum
#print axioms brace_map
#print axioms Q₂_map
end Scalar
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
end
