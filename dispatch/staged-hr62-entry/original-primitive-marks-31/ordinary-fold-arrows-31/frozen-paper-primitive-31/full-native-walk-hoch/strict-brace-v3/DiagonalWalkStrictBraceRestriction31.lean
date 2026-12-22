import HigherReconstruction.DiagonalWalkStrictInsertion31

/-! The literal first brace and its commutator restrict along the
actual Table push, using the same endings/beginnings and Koszul sign. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {A : L.Embedding M}
variable {x y z d a₀ : S} {p q n s : ℤ}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000

theorem endings_middle_eq31 (f : TermsAt L (p+1)) (g : TermsAt L (q+1))
    (v : Walk L d z) (w : Walk L x y)
    {u u' : Walk L y d} {h : v.deg+u.deg+w.deg+(p+q+1)=n} {h' : v.deg+u'.deg+w.deg+(p+q+1)=n}
    (e : u=u') : endings f g v u w h = endings f g v u' w h' := by
  subst u'
  rfl

theorem beginnings_prefix_eq31 (f : TermsAt L (p+1)) (g : TermsAt L (q+1)) (w : Walk L x y)
    {v v' : Walk L y z} {h : v.deg+w.deg+(p+q+1)=n} {h' : v'.deg+w.deg+(p+q+1)=n}
    (e : v=v') : beginnings f g v w h = beginnings f g v' w h' := by
  subst v'
  rfl

namespace Fits
variable {f : TermsAt L (p+1)} {F : TermsAt M (p+1)} {g : TermsAt L (q+1)} {G : TermsAt M (q+1)}
variable (H : Fits A f F) (J : Fits A g G)
include H J

theorem map_endings31 (v : Walk L d z) (w : Walk L x y) :
    ∀ (u : Walk L y d) (h : v.deg+u.deg+w.deg+(p+q+1)=n),
      A.push x z n (endings f g v u w h) =
        endings F G (v.map A) (u.map A) (w.map A)
          (by rw [deg_map,deg_map,deg_map]; exact h) := by
  induction w with
  | nil =>
      intro u h
      exact H.map_insertion31 J v u (.nil x) h
  | @cons y t s a w ih =>
      intro u h
      let u' := u.append (.cons a (.nil y))
      have h' : v.deg+u'.deg+w.deg+(p+q+1)=n := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have e : u'.map A = (u.map A).append (.cons (A.push y t s a) (.nil (A.obj y))) :=
        map_append A u (.cons a (.nil y))
      let b := A.push y t s a
      let vM := v.map A
      let uM := u.map A
      let wM := w.map A
      have hM : vM.deg+uM.deg+(s-1+wM.deg)+(p+q+1)=n := by
        dsimp only [vM,uM,wM]
        rw [deg_map,deg_map,deg_map]
        exact h
      let uM' := uM.append (.cons b (.nil (A.obj y)))
      have hM' : vM.deg+uM'.deg+wM.deg+(p+q+1)=n := by
        dsimp only [uM']
        rw [deg_append,deg_cons,deg_nil]
        omega
      have hI : vM.deg+uM.deg+(cons b wM).deg+(p+q+1)=n := by
        rw [deg_cons];exact hM
      calc
        _ = A.push x z n (insertionTerm31 f g v u (.cons a w) h + endings f g v u' w h') :=
          congrArg (A.push x z n) (endings_cons f g v u a w h)
        _ = A.push x z n (insertionTerm31 f g v u (.cons a w) h)+A.push x z n (endings f g v u' w h') :=
          map_add _ _ _
        _ = insertionTerm31 F G vM uM (.cons b wM) hI+endings F G vM uM' wM hM' :=
          congrArg₂ (·+·) (H.map_insertion31 J v u (.cons a w) h)
            ((ih u' h').trans (endings_middle_eq31 F G vM wM (h':=hM') e))
        _ = _ := (endings_cons F G vM uM b wM hM).symm

theorem map_beginnings31 (w : Walk L x y) :
    ∀ (v : Walk L y z) (h : v.deg+w.deg+(p+q+1)=n),
      A.push x z n (beginnings f g v w h) =
        beginnings F G (v.map A) (w.map A) (by rw [deg_map,deg_map]; exact h) := by
  induction w with
  | nil =>
      intro v h
      have h' : v.deg+(nil (L:=L) x).deg+(nil (L:=L) x).deg+(p+q+1)=n := by
        rw [deg_nil,add_zero]; exact h
      exact H.map_endings31 J v (.nil x) (.nil x) h'
  | @cons y t s a w ih =>
      intro v h
      let v' := v.append (.cons a (.nil y))
      have h' : v'.deg+w.deg+(p+q+1)=n := by
        dsimp [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have he : v.deg+(nil (L:=L) t).deg+(cons a w).deg+(p+q+1)=n := by
        rw [deg_nil,add_zero]; exact h
      have e : v'.map A = (v.map A).append (.cons (A.push y t s a) (.nil (A.obj y))) :=
        map_append A v (.cons a (.nil y))
      let b := A.push y t s a
      let vM := v.map A
      let wM := w.map A
      have hM : vM.deg+(s-1+wM.deg)+(p+q+1)=n := by
        dsimp only [vM,wM]
        rw [deg_map,deg_map]
        exact h
      let vM' := vM.append (.cons b (.nil (A.obj y)))
      have hM' : vM'.deg+wM.deg+(p+q+1)=n := by
        dsimp only [vM']
        rw [deg_append,deg_cons,deg_nil]
        omega
      have hI : vM.deg+(nil (L:=M) (A.obj t)).deg+(cons b wM).deg+(p+q+1)=n := by
        rw [deg_nil,add_zero,deg_cons];exact hM
      let sign (a : (M.hom (A.obj x) (A.obj z)).X n) := twist (q*(s-1)) a
      calc
        _ = A.push x z n (endings f g v (.nil t) (.cons a w) he+twist (q*(s-1)) (beginnings f g v' w h')) :=
          congrArg (A.push x z n) (beginnings_cons f g v a w h)
        _ = A.push x z n (endings f g v (.nil t) (.cons a w) he)+
              sign (A.push x z n (beginnings f g v' w h')) := by dsimp only [sign];rw [map_add,twist_map]
        _ = endings F G vM (.nil (A.obj t)) (.cons b wM) hI+sign (beginnings F G vM' wM hM') :=
          congrArg₂ (·+·) (H.map_endings31 J v (.cons a w) (.nil t) he)
            (congrArg sign ((ih v' h').trans (beginnings_prefix_eq31 F G wM (h':=hM') e)))
        _ = _ := (beginnings_cons F G vM b wM hM).symm

theorem map_brace31 : Fits A (brace f g) (brace F G) := by
  intro x y n w h
  exact H.map_beginnings31 J w (.nil y) (by rw [deg_nil,zero_add]; exact h)

theorem map_commutator31 : Fits A (commutator f g) (commutator F G) := by
  intro x y n w h
  unfold commutator
  rw [map_sub,twist_map,H.map_brace31 J,J.map_brace31 H]
end Fits

#print axioms Fits.map_endings31
#print axioms Fits.map_beginnings31
#print axioms Fits.map_brace31
#print axioms Fits.map_commutator31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
