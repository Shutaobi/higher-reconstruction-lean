import HigherReconstruction.DiagonalWalkNativeHochTensorEndings31

/-! Literal all-arity suspended brace on the full homogeneous tensor
family. The sign crosses exactly the portion of the same original
composable word preceding the insertion. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z : S} {p q n : ℤ}
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 155000

def nativeHochTensorBeginnings31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (v : Walk L y z) (w : Walk L x y) :
    v.deg+w.deg+(p+q+1)=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y w => ∀ v : Walk L y z, v.deg+w.deg+(p+q+1)=n → (L.hom x z).X n)
    (fun v h => nativeHochTensorEndings31 (n:=n) F G v (.nil x) (.nil x)
      (by simpa only [deg_nil,add_zero] using h))
    (fun {a b i} t w ih v h =>
      nativeHochTensorEndings31 (n:=n) F G v (.nil b) (.cons t w) (by rw [deg_nil];omega)+
        twist (q*(i-1)) (ih (v.append (.cons t (.nil a))) (by
          rw [deg_append,deg_cons,deg_nil]
          change v.deg+(i-1+w.deg)+(p+q+1)=n at h
          omega))) w v

theorem nativeHochTensorBeginnings_agrees31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (w : Walk L x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+w.deg+(p+q+1)=n),
      nativeHochTensorBeginnings31 F G v w h =
        beginnings (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v w h := by
  induction w with
  | nil =>
      intro z v h
      have he : v.deg+(Walk.nil (L:=L) x).deg+(Walk.nil (L:=L) x).deg+(p+q+1)=n := by
        simpa only [deg_nil,add_zero] using h
      exact nativeHochTensorEndings_agrees31 (n:=n) F G v (.nil x) (.nil x) he
  | @cons y t i a w ih =>
      intro z v h
      let v' := v.append (.cons a (.nil y))
      have h₀ : v.deg+(Walk.nil (L:=L) t).deg+(Walk.cons a w).deg+(p+q+1)=n := by rw [deg_nil];omega
      have h' : v'.deg+w.deg+(p+q+1)=n := by
        dsimp only [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      calc
        nativeHochTensorBeginnings31 F G v (.cons a w) h =
            nativeHochTensorEndings31 F G v (.nil t) (.cons a w) h₀+
              twist (q*(i-1)) (nativeHochTensorBeginnings31 F G v' w h') := rfl
        _ = endings (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v (.nil t) (.cons a w) h₀+
              twist (q*(i-1)) (beginnings (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v' w h') :=
          congrArg₂ (·+·) (nativeHochTensorEndings_agrees31 F G v (.cons a w) (.nil t) h₀)
            (congrArg (twist (q*(i-1))) (ih v' h'))
        _ = _ := (beginnings_cons (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v a w h).symm

def nativeHochTensorBraceTerms31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    TermsAt L (p+q+1) :=
  fun {_ y _} w h => nativeHochTensorBeginnings31 F G (.nil y) w (by rw [deg_nil,zero_add];exact h)

theorem nativeHochTensorBraceTerms_agrees31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    nativeHochTensorBraceTerms31 F G w h =
      brace (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) w h :=
  nativeHochTensorBeginnings_agrees31 F G w (.nil y) (by rw [deg_nil,zero_add];exact h)

def nativeHochTensorCommTerms31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1)) :
    TermsAt L (p+q+1) :=
  fun w h => nativeHochTensorBraceTerms31 F G w h-
    twist (p*q) (nativeHochTensorBraceTerms31 G F w (by omega))

theorem nativeHochTensorCommTerms_agrees31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    nativeHochTensorCommTerms31 F G w h =
      commutator (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) w h :=
  congrArg₂ (·-·) (nativeHochTensorBraceTerms_agrees31 F G w h)
    (congrArg (twist (p*q)) (nativeHochTensorBraceTerms_agrees31 G F w (by omega)))

#print axioms nativeHochTensorBeginnings_agrees31
#print axioms nativeHochTensorBraceTerms_agrees31
#print axioms nativeHochTensorCommTerms_agrees31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
