import HigherReconstruction.LNRead
import HigherReconstruction.LNExpand
import HigherReconstruction.LNReturn
import HigherReconstruction.LMDG
import HigherReconstruction.LMBlock
/-! A first-step formula for paths with one mark. The singleton
twists are literally zero on the padded matrix, so only the one
genuine slot remains there. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

theorem upper_zero : Upper (0 : Mat k A N) := fun _ _ _ => rfl

theorem zero_paths (i j : Fin N) :
    paths (0 : Mat k A N) i j = if i=j then 1 else 0 := by
  rw [step _ upper_zero]
  simp

theorem zero_image (F : List A → Letters k B) : image F (0 : Mat k A N) = 0 := by
  funext i j
  rw [image,zero_paths]
  split
  · rw [← word_nil,taylor_word]
    rfl
  · exact map_zero _

theorem sandwich_empty (x : Mat k A N) (Y : WMat k A N) (i j : Fin N) :
    sandwich (paths 0) x Y i j = ∑ b, letter (x i b) * Y b j := by
  rw [sandwich,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [zero_paths,if_true,one_mul]
  · intro a _ h
    simp [zero_paths,Ne.symm h]

theorem splice_step {δ : Mat k A N} (d : Upper δ) (ε x : Mat k A N) (i j : Fin N) :
    splice δ ε x i j =
      (∑ b, letter (x i b) * paths ε b j) +
      ∑ v, letter (δ i v) * splice δ ε x v j := by
  have e (a : Fin N) : paths δ i a =
      paths (0 : Mat k A N) i a + ∑ v, letter (δ i v) * paths δ v a := by
    rw [zero_paths]
    exact step δ d i a
  rw [← sandwich_empty]
  simp only [splice,sandwich,e,add_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]
  congr 1
  exact sum_swap₂ _

theorem splice_empty (x : Mat k A N) (i j : Fin N) :
    splice 0 0 x i j = letter (x i j) := by
  rw [splice,sandwich_empty,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [zero_paths,if_true,mul_one]
  · intro b _ h
    simp [zero_paths,h]

theorem sandwich_au (X Y : WMat k A N) (x : Mat k A N) (i j : Fin N) :
    counit k A (sandwich X x Y i j) = 0 := by simp [sandwich]

#print axioms splice_step
#print axioms splice_empty

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Label and degree control for one or two marks. A closed marked
tensor cannot create an endpoint on any padded slot. Powers of the
twist may be empty, but a marked slot is genuinely present. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {O : Type z} {H : Incidence A O} {H' : Incidence B O}
    {L : Layout O N} {a b c : Fin 4} {δ ε η x y : Mat k A N}
    {g : A → ℤ} {h : B → ℤ} {F : List A → Letters k B}

theorem path_join {l r : List A} {i j t : O}
    (p : H.Path i j l) (q : H.Path j t r) : H.Path i t (l++r) := by
  induction p with
  | nil => exact q
  | cons hi hj _ ih => exact .cons hi hj (ih q)

theorem word_slot (x : Letters k A) :
    letter x ∈ Supported k (fun w => ∃ a ∈ x.support, w = [a]) := by
  apply combination_mem
  intro a ha
  exact supported_word ⟨a,ha,rfl⟩

theorem paths_walk (δ : Mat k A N) (i j : Fin N) :
    paths δ i j ∈ Supported k (Walk δ i j) := by
  unfold paths
  refine Submodule.sum_mem _ fun n hn => ?_
  clear hn
  induction n generalizing i with
  | zero =>
    simp only [layer]
    split
    next e =>
      subst j
      rw [← word_nil]
      exact supported_word (.done i)
    next => exact Submodule.zero_mem _
  | succ n ih =>
    simp only [layer]
    refine Submodule.sum_mem _ fun v _ => ?_
    refine supported_mul (word_slot (δ i v)) (ih v) ?_
    rintro _ w ⟨a,ha,rfl⟩ hw
    exact .edge ha hw

def Good (L : Layout O N) (H : Incidence A O) (g : A → ℤ)
    (a b : Fin 4) (n : ℤ) (i j : Fin N) (w : List A) : Prop :=
  H.Path (L.atSlot a i) (L.atSlot b j) w ∧ degree g w = n ∧
    (w = [] → i = j ∧ a = b) ∧ (w ≠ [] → i ∈ L.active a ∧ j ∈ L.active b)

def Traced (L : Layout O N) (H : Incidence A O) (g : A → ℤ)
    (a b : Fin 4) (n : ℤ) (T : WMat k A N) : Prop :=
  ∀ i j, T i j ∈ Supported k (Good L H g a b n i j)

theorem paths_traced (t : L.Typed H a a δ) (d : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ) :
    Traced L H g a a 0 (paths δ) := by
  intro i j
  refine supported_imp (paths_walk δ i j) ?_
  intro w p
  obtain ⟨f,s⟩ := walk_typed t p
  refine ⟨f,walk_grade d p,?_,s⟩
  rintro rfl
  cases p
  exact ⟨rfl,rfl⟩

theorem sandwich_traced {U V : WMat k A N} {p q r : ℤ}
    (s : Traced L H g a a 0 U)
    (t : L.Typed H a b x) (d : IsGrade g (fun _ => 0) (fun _ => 0) p x)
    (w : Traced L H g b c q V)
    (total : p+q=r) : Traced L H g a c r (sandwich U x V) := by
  intro i j
  unfold sandwich
  refine Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun l _ => ?_
  have hx : U i v * letter (x v l) ∈ Supported k (fun z =>
      H.Path (L.atSlot a i) (L.atSlot b l) z ∧ degree g z = p ∧
        i ∈ L.active a ∧ l ∈ L.active b ∧ z ≠ []) := by
    refine supported_mul (s i v) (word_slot (x v l)) ?_
    rintro left _ ⟨path,deg,eq,act⟩ ⟨u,hu,rfl⟩
    obtain ⟨hv,hl,h1,h2⟩ := t _ _ _ hu
    refine ⟨path_join path (.cons h1 h2 (.nil _)),?_,?_,hl,by simp⟩
    · rw [degree_append,deg,zero_add]
      simpa [degree] using d _ _ _ hu
    · by_cases e : left=[]
      · rwa [(eq e).1]
      · exact (act e).1
  refine supported_mul hx (w l j) ?_
  rintro left right ⟨p1,d1,hi,hl,nl⟩ ⟨p2,d2,e2,a2⟩
  refine ⟨path_join p1 p2,by rw [degree_append,d1,d2,total],?_,fun _ => ⟨hi,?_⟩⟩
  · intro e
    exact (nl (List.append_eq_nil_iff.mp e).1).elim
  · by_cases e : right=[]
    · rwa [← (e2 e).1,← (e2 e).2]
    · exact (a2 e).2

#print axioms sandwich_traced

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Typedness and grading are preserved by the actual higher rows;
the corrected homotopy is supported in the same singleton corner. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {O : Type z} {H : Incidence A O} {H' : Incidence B O}
    {L : Layout O N} {a b c : Fin 4} {δ ε η x y : Mat k A N}
    {g : A → ℤ} {h : B → ℤ} {F : List A → Letters k B}

theorem traced_image {n : ℤ} {T : WMat k A N} (p : Traced L H g a b n T)
    (ty : IncidenceRow H H' F) (gr : ∀ w, w ≠ [] → ∀ s ∈ (F w).support, h s = degree g w) :
    L.Typed H' a b (fun i j => taylor F (T i j)) ∧
    IsGrade h (fun _ => 0) (fun _ => 0) n (fun i j => taylor F (T i j)) := by
  have z (i j : Fin N) (s : B) (hs : s ∈ (taylor F (T i j)).support) :
      ∃ w, w ≠ [] ∧ Good L H g a b n i j w ∧ s ∈ (F w).support := by
    by_contra ex
    apply (Finsupp.mem_support_iff.mp hs)
    change ((Finsupp.lapply s).comp (taylor F)) (T i j) = 0
    refine linear_kill _ ?_ (p i j)
    intro w hw
    rw [LinearMap.comp_apply,Finsupp.lapply_apply,taylor_word]
    cases w with
    | nil => rfl
    | cons c w =>
      exact Finsupp.notMem_support_iff.mp fun e => ex ⟨_,by simp,hw,e⟩
  constructor
  · intro i j s hs
    obtain ⟨w,ne,⟨path,_,_,act⟩,q⟩ := z i j s hs
    exact ⟨(act ne).1,(act ne).2,ty path s q⟩
  · intro i j s hs
    obtain ⟨w,ne,⟨_,d,_,_⟩,q⟩ := z i j s hs
    simpa only [add_zero,sub_zero] using (gr w ne s q).trans d

theorem splice_traced {p : ℤ}
    (dt : L.Typed H a a δ) (dg : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (et : L.Typed H b b ε) (eg : IsGrade g (fun _ => 0) (fun _ => 0) 0 ε)
    (xt : L.Typed H a b x) (xg : IsGrade g (fun _ => 0) (fun _ => 0) p x) :
    Traced L H g a b p (splice δ ε x) :=
  sandwich_traced (paths_traced dt dg) xt xg (paths_traced et eg) (add_zero p)

theorem twice_traced {p q : ℤ}
    (dt : L.Typed H a a δ) (dg : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (et : L.Typed H b b ε) (eg : IsGrade g (fun _ => 0) (fun _ => 0) 0 ε)
    (zt : L.Typed H c c η) (zg : IsGrade g (fun _ => 0) (fun _ => 0) 0 η)
    (xt : L.Typed H a b x) (xg : IsGrade g (fun _ => 0) (fun _ => 0) p x)
    (yt : L.Typed H b c y) (yg : IsGrade g (fun _ => 0) (fun _ => 0) q y) :
    Traced L H g a c (p+q) (twice δ ε η x y) :=
  sandwich_traced (paths_traced dt dg) xt xg (splice_traced et eg zt zg yt yg) rfl

#print axioms traced_image
#print axioms twice_traced

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Decode the genuine suspended dg terms at the two marked slots.
The pair has the bar sign, so its degree-zero value is minus the
geometric composite. The first slot of the composition below belongs
to a singleton, not to an independently chosen upper-triangular model. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

namespace Grid
variable (D : Grid M X) {δ ε : Mat k D.Key N}

theorem dg_diff (d : Upper δ) (e : Upper ε) (x : Mat k D.Key N) (i j : Fin N) :
    diff D.raw δ ε x i j = unary D.raw (x i j) +
      (∑ b, Rectifier.pair D.raw (x i b) (ε b j)) +
      ∑ v, Rectifier.pair D.raw (δ i v) (x v j) := by
  rw [← splice_taylor D.raw rfl,splice_step d ε x i j,map_add,map_sum,map_sum]
  have au (a b : Fin N) : counit k D.Key (splice δ ε x a b) = 0 := sandwich_au _ _ _ _ _
  simp only [D.head,empty_path ε e,first ε e,au,splice_read d e,
    zero_smul,zero_add,Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro v _ hv
    simp [hv]

theorem dg_pair (e : Upper ε) (x y : Mat k D.Key N) (i j : Fin N) :
    comp D.raw 0 ε 0 x y i j = ∑ v, Rectifier.pair D.raw (x i v) (y v j) := by
  rw [← twice_taylor D.raw rfl,twice,sandwich_empty,map_sum]
  have au (a b : Fin N) : counit k D.Key (splice ε 0 y a b) = 0 :=
    sandwich_au _ _ _ _ _
  simp only [D.head,au,zero_smul,zero_add,splice_read e upper_zero]

theorem dg_zero (x : Mat k D.Key N) (i j : Fin N) :
    diff D.raw 0 0 x i j = unary D.raw (x i j) := by
  rw [D.dg_diff upper_zero upper_zero]
  simp

theorem dg_ex (d : Upper δ) {y : Mat k D.Key N} (dy : diff D.raw δ 0 y = 0)
    (i j : Fin N) :
    unary D.raw (y i j) + (∑ v, Rectifier.pair D.raw (δ i v) (y v j)) = 0 := by
  have h := congrFun (congrFun dy i) j
  rw [D.dg_diff d upper_zero] at h
  simpa using h

theorem dg_ep (d : Upper δ) {x : Mat k D.Key N} (dx : diff D.raw 0 δ x = 0)
    (i j : Fin N) :
    unary D.raw (x i j) + (∑ v, Rectifier.pair D.raw (x i v) (δ v j)) = 0 := by
  have h := congrFun (congrFun dx i) j
  rw [D.dg_diff upper_zero d] at h
  simpa using h

#print axioms dg_pair
#print axioms dg_diff
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Unsuspended components in the *same* original homogeneous basis.
The input hypotheses below are the true typed supports, not claims of
any realized differential or product identity. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

variable {L : Layout O N} {a b : Fin 4} {H : Incidence A O} {g : A → ℤ}
    {p : ℤ} {x y : Mat k A N}

def At (L : Layout O N) (H : Incidence A O) (g : A → ℤ)
    (a b : Fin 4) (p : ℤ) (x : Mat k A N) : Prop :=
  L.Typed H a b x ∧ IsGrade g (fun _ => 0) (fun _ => 0) p x

theorem At.minus (u : At L H g a b p x) (v : At L H g a b p y) :
    At L H g a b p (x - y) := by
  have f (i j : Fin N) (s : A) (hs : s ∈ ((x-y) i j).support) :
      s ∈ (x i j).support ∨ s ∈ (y i j).support := by
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hs) (by
      rw [Pi.sub_apply,Pi.sub_apply,Finsupp.sub_apply,Finsupp.notMem_support_iff.mp hn.1,
        Finsupp.notMem_support_iff.mp hn.2,sub_zero])
  exact ⟨fun i j s hs => (f i j s hs).elim (u.1 i j s) (v.1 i j s),
         fun i j s hs => (f i j s hs).elim (u.2 i j s) (v.2 i j s)⟩

theorem At.outside (u : At L H g a b p x) (i j : Fin N)
    (off : i ∉ L.active a ∨ j ∉ L.active b) : x i j = 0 := by
  by_contra h
  obtain ⟨s,hs⟩ := Finsupp.support_nonempty_iff.mpr h
  have h' := u.1 i j s hs
  exact off.elim (fun t => t h'.1) (fun t => t h'.2.1)

namespace Grid
variable (D : Grid M X) (L : Layout O N) (a b : Fin 4)

def row (n : ℤ) (x : Mat k D.Key N) (i j : Fin N) :
    cell M X (L.atSlot a i) (L.atSlot b j) n :=
  D.read (L.atSlot a i) (L.atSlot b j) n (x i j)

theorem row_place (n : ℤ) {x : Mat k D.Key N} (u : At L D.inc D.g a b (n-1) x)
    (i j : Fin N) :
    D.put (L.atSlot a i) (L.atSlot b j) n (D.row L a b n x i j) = x i j := by
  apply D.put_read
  intro s hs
  obtain ⟨_,_,q,t⟩ := u.1 _ _ _ hs
  have eq : s.1.2.2 - 1 = n-1 := by simpa only [Grid.g,add_zero,sub_zero] using u.2 _ _ _ hs
  exact Prod.ext q (Prod.ext t (show s.1.2.2 = n by omega))

theorem row_d (n : ℤ) {x : Mat k D.Key N} (u : At L D.inc D.g a b (n-1) x)
    (i j : Fin N) :
    D.read (L.atSlot a i) (L.atSlot b j) (n+1) (unary D.raw (x i j)) =
      (M.dg.hom (X (L.atSlot b j)) (X (L.atSlot a i))).d n (D.row L a b n x i j) := by
  rw [← D.row_place L a b n u i j,D.differential,D.read_put]

theorem row_mul (c : Fin 4) (n p : ℤ) {x y : Mat k D.Key N}
    (u : At L D.inc D.g a b (n-1) x) (v : At L D.inc D.g b c (p-1) y)
    (i s j : Fin N) :
    D.read (L.atSlot a i) (L.atSlot c j) (n+p) (Rectifier.pair D.raw (x i s) (y s j)) =
      koszulSign k (n-1) • M.dg.m (show n+p=n+p from rfl)
        (D.row L a b n x i s) (D.row L b c p y s j) := by
  rw [← D.row_place L a b n u i s,← D.row_place L b c p v s j,D.product,map_smul,D.read_put]

#print axioms row_d
#print axioms row_mul
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Decode the two closed maps and the corrected inverse homotopy on
a single actual summand. With b₁ = +d the projection is the negative
of the first suspended mark, and homotopy h₁−h₂ needs no extra sign. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

namespace Grid
variable (D : Grid M X) (L : Layout O N) (a b : Fin 4)
    {δ x y h unit : Mat k D.Key N}
local notation "tag" => L.atSlot a
local notation "obj" => L.atSlot b

theorem decode_ex (up : Upper δ) (dt : At L D.inc D.g b b 0 δ)
    (yt : At L D.inc D.g b a (-1) y) (dy : diff D.raw δ 0 y = 0)
    (i r : Fin N) :
    (M.dg.hom (X (tag r)) (X (obj i))).d 0 (D.row L b a 0 y i r) +
      (∑ j, M.dg.m (show (1:ℤ)+0=0+1 by decide)
        (D.vector L b δ i j) (D.row L b a 0 y j r)) = 0 := by
  have u := congrArg (D.read (obj i) (tag r) (0+1)) (D.dg_ex up dy i r)
  rw [map_add,map_sum,map_zero,D.row_d L b a 0 yt] at u
  have f (j : Fin N) :
      D.read (obj i) (tag r) (0+1) (Rectifier.pair D.raw (δ i j) (y j r)) =
      M.dg.m (show (1:ℤ)+0=0+1 by decide)
        (D.vector L b δ i j) (D.row L b a 0 y j r) := by
    have u₀ := D.row_mul L b b a 1 0 dt yt i j r
    rw [sub_self,show koszulSign k 0 = 1 by simp [koszulSign],one_smul] at u₀
    exact u₀
  simpa only [f] using u

theorem decode_ep (up : Upper δ) (dt : At L D.inc D.g b b 0 δ)
    (xt : At L D.inc D.g a b (-1) x) (dx : diff D.raw 0 δ x = 0)
    (r i : Fin N) :
    (M.dg.hom (X (obj i)) (X (tag r))).d 0 (- D.row L a b 0 x r i) =
      ∑ j, M.dg.m (zero_add 1) (- D.row L a b 0 x r j) (D.vector L b δ j i) := by
  have u := congrArg (D.read (tag r) (obj i) (0+1)) (D.dg_ep up dx r i)
  rw [map_add,map_sum,map_zero,D.row_d L a b 0 xt] at u
  have f (j : Fin N) :
      D.read (tag r) (obj i) (0+1) (Rectifier.pair D.raw (x r j) (δ j i)) =
      M.dg.m (zero_add 1) (- D.row L a b 0 x r j) (D.vector L b δ j i) := by
    have u₀ := D.row_mul L a b b 0 1 xt dt r j i
    rw [show koszulSign k (0-1) = -1 by unfold koszulSign;rw [if_neg (by decide)],
      neg_one_smul] at u₀
    rw [map_neg,LinearMap.neg_apply]
    exact u₀
  simp only [f] at u
  rw [map_neg]
  exact (neg_eq_of_add_eq_zero_right u)

theorem decode_h (up : Upper δ)
    (xt : At L D.inc D.g a b (-1) x) (yt : At L D.inc D.g b a (-1) y)
    (ht : At L D.inc D.g a a (-2) h)
    (ret : diff D.raw 0 0 h = comp D.raw 0 δ 0 x y - unit)
    (r : Fin N) (mark : unit r r = D.put (tag r) (tag r) 0 (M.dg.id (X (tag r)))) :
    (M.dg.hom (X (tag r)) (X (tag r))).d (-1) (D.row L a a (-1) h r r) =
      (∑ i, M.dg.m (zero_add 0) (- D.row L a b 0 x r i) (D.row L b a 0 y i r))
        - M.dg.id (X (tag r)) := by
  have u := congrFun (congrFun ret r) r
  rw [D.dg_zero,Pi.sub_apply,Pi.sub_apply,D.dg_pair up,mark] at u
  have v := congrArg (D.read (tag r) (tag r) 0) u
  rw [map_sub,map_sum,D.read_put] at v
  have f (j : Fin N) :
      D.read (tag r) (tag r) 0 (Rectifier.pair D.raw (x r j) (y j r)) =
      M.dg.m (zero_add 0) (- D.row L a b 0 x r j) (D.row L b a 0 y j r) := by
    have u₀ := D.row_mul L a b a 0 0 xt yt r j r
    rw [show koszulSign k (0-1) = -1 by unfold koszulSign;rw [if_neg (by decide)],
      neg_one_smul] at u₀
    rw [map_neg,LinearMap.neg_apply]
    exact u₀
  simp only [f] at v
  have ht' : At L D.inc D.g a a (-1-1) h := by rw [show (-1:ℤ)-1 = -2 by decide]; exact ht
  have d := D.row_d L a a (-1) ht' r r
  exact d.symm.trans v

#print axioms decode_ex
#print axioms decode_ep
#print axioms decode_h
end Grid

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end


