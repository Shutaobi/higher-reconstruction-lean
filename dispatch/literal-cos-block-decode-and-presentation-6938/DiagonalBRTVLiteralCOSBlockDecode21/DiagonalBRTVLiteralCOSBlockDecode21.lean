import HigherReconstruction.DiagonalSelectedTwTransit

/-! Read one original bar block in the exact homogeneous target corner.
The chosen value is forced by the injective Code, using its actual
ToDG.weight. Neither an envelope nor an all-word adjunction is an input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

def blockValue21 (w : List (Sigma J)) : Y.c.X (degree (susp J) w + 1) :=
  (T.weight w).choose

theorem put_blockValue21 (w : List (Sigma J)) :
    Z.put (degree (susp J) w + 1) (blockValue21 Z T w) = f w :=
  (T.weight w).choose_spec

theorem blockValue_eq21 (w : List (Sigma J))
    (x : Y.c.X (degree (susp J) w + 1))
    (hx : Z.put (degree (susp J) w + 1) x = f w) :
    blockValue21 Z T w = x :=
  Z.inj _ ((put_blockValue21 Z T w).trans hx.symm)

theorem blockValue_zero21 (w : List (Sigma J)) (hw : f w = 0) :
    blockValue21 Z T w = 0 :=
  blockValue_eq21 Z T w 0 ((map_zero (Z.put _)).trans hw.symm)

theorem blockValue_empty21 : blockValue21 Z T [] = 0 :=
  blockValue_zero21 Z T [] T.empty

theorem blockValue_high21 (w : List (Sigma J)) (hu : u ∈ w)
    (hw : 2 ≤ w.length) : blockValue21 Z T w = 0 :=
  blockValue_zero21 Z T w (T.high w hu hw)

theorem put_blockValue_cast21 (w : List (Sigma J)) (n : ℤ)
    (hn : degree (susp J) w + 1 = n) :
    Z.put n (cast (congrArg Y.c.X hn) (blockValue21 Z T w)) = f w := by
  subst n
  exact put_blockValue21 Z T w

theorem singletonBlockDegree21 (n : ℤ) (i : J n) :
    degree (susp J) [⟨n,i⟩] + 1 = n := by
  change n - 1 + 0 + 1 = n
  omega

def singletonBlockValue21 (n : ℤ) (i : J n) : Y.c.X n :=
  cast (congrArg Y.c.X (singletonBlockDegree21 n i)) (blockValue21 Z T [⟨n,i⟩])

theorem put_singletonBlockValue21 (n : ℤ) (i : J n) :
    Z.put n (singletonBlockValue21 Z T n i) = f [⟨n,i⟩] :=
  put_blockValue_cast21 Z T [⟨n,i⟩] n (singletonBlockDegree21 n i)

theorem singletonBlockValue_unit21 (j : J 0)
    (U : ToDG Z (⟨0,j⟩ : Sigma J) m f) :
    singletonBlockValue21 Z U 0 j = Y.u :=
  Z.inj 0 ((put_singletonBlockValue21 Z U 0 j).trans U.unit)

#print axioms blockValue21
#print axioms blockValue_eq21
#print axioms blockValue_empty21
#print axioms blockValue_high21
#print axioms put_singletonBlockValue21
#print axioms singletonBlockValue_unit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
