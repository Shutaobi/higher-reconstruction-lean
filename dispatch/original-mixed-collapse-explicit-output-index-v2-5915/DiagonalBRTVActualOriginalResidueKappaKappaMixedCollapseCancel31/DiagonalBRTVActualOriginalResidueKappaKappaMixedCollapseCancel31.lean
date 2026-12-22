import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkFaces

/-! The left edge overlap on the original graph: two κ letters
followed by one right-to-κ letter. The mixed product is the
original target action. The two signed binary paths cancel at
the same output degree, before any scan or relative quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {X Z : S.supported.Obj} {p q t r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "κ" => originalResidueInSupport31 S

theorem originalResidueGraphKappaKappaMixedDoubleCollapse_cancel31
    (f : TermsAt (G) r) (v : Table.Walk (G) (.inl ()) (.inl ()))
    (w : Table.Walk (G) (.inr Z) (.inr X))
    (a : ((G).hom (.inl ()) (.inl ())).X p)
    (b : ((G).hom (.inl ()) (.inl ())).X q)
    (c : ((G).hom (.inr X) (.inl ())).X t)
    (h : v.deg+(p-1+(q-1+(t-1+w.deg)))+r+2=n) :
    twist (v.deg+(r+1)+(p-1))
        (collapse f (n:=n) (p:=p+q) (q:=t) v
          ((G).m (a:=.inl ()) (b:=.inl ()) (c:=.inl ()) rfl a b) c w (by omega)) +
      twist ((v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))).deg+(r+1)+(q-1))
        (collapse f (n:=n) (p:=p) (q:=q+t) v a
          ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl b c) w (by omega)) = 0 := by
  let ab : ((G).hom (.inl ()) (.inl ())).X (p+q) :=
    (G).m (a:=.inl ()) (b:=.inl ()) (c:=.inl ()) rfl a b
  let bc : ((G).hom (.inr X) (.inl ())).X (q+t) :=
    S.supported.dg.m (a:=X) (b:=κ) (c:=κ) rfl b c
  have hbc : (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl b c = bc :=
    originalResidueGraph_targetAction31 S (X:=X) rfl b c
  let mA : ((G).hom (.inr X) (.inl ())).X ((p+q)+t) :=
    (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl ab c
  let mB : ((G).hom (.inr X) (.inl ())).X (p+(q+t)) :=
    (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl a bc
  have hA : v.deg+(((p+q)+t)-1+w.deg)+r=n := by omega
  have hB : v.deg+((p+(q+t))-1+w.deg)+r=n := by omega
  let zA : ((G).hom (.inr Z) (.inl ())).X n := Slot f v w hA mA
  let zB : ((G).hom (.inr Z) (.inl ())).X n := Slot f v w hB mB
  have eh : p+(q+t)=(p+q)+t := by omega
  have hNative : mA = (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) eh a
      ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) rfl b c) :=
    (G).assoc (a:=.inr X) (b:=.inl ()) (c:=.inl ()) (d:=.inl ()) rfl rfl a b c
  have ha : mA = (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) eh a bc :=
    hNative.trans (congrArg (fun x : ((G).hom (.inr X) (.inl ())).X (q+t) =>
      (G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) eh a x) hbc)
  have read (j : ℤ) (ej : p+(q+t)=j) (hj : v.deg+(j-1+w.deg)+r=n) :
      zB = Slot f v w hj ((G).m (a:=.inr X) (b:=.inl ()) (c:=.inl ()) ej a bc) := by
    subst j
    rfl
  have hz : zA = zB :=
    (congrArg (fun x : ((G).hom (.inr X) (.inl ())).X ((p+q)+t) => Slot f v w hA x) ha).trans
      (read ((p+q)+t) eh hA).symm
  let jA : ℤ := v.deg+(r+1)+(p-1)
  let jB : ℤ := (v.append (.cons a (Table.Walk.nil (L:=(G)) (Sum.inl ())))).deg+(r+1)+(q-1)
  let iA : ℤ := v.deg+r+((p+q)-1)
  let iB : ℤ := v.deg+r+(p-1)
  have he : jA+iA=(jB+iB)+1 := by
    dsimp only [jA,jB,iA,iB]
    rw [deg_append,deg_cons,deg_nil]
    omega
  have combine (i j : ℤ) (z : ((G).hom (.inr Z) (.inl ())).X n) :
      twist i (twist j z) = twist (i+j) z := by
    unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  have h₁ : twist jA (twist iA zA) = -twist (jB+iB) zA :=
    (combine jA iA zA).trans
      ((congrArg (fun j : ℤ => twist j zA) he).trans (twist_succ (jB+iB) zA))
  have h₂ : twist jB (twist iB zB) = twist (jB+iB) zA :=
    (combine jB iB zB).trans (congrArg (fun z => twist (jB+iB) z) hz.symm)
  rw [hbc]
  unfold collapse
  change twist jA (twist iA zA) + twist jB (twist iB zB) = 0
  rw [h₁,h₂,neg_add_cancel]

#print axioms originalResidueGraphKappaKappaMixedDoubleCollapse_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
