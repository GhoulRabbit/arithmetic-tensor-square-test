import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The finite register construction of Section 3.
Rows are outputs. The outer bit is horizontal, and the other two
indices of a gate are vertical. -/
namespace Square157

abbrev Bit := Fin 2
abbrev F := ZMod 2
abbrev Square (A I : Type) := Matrix (A × I) (A × I) F
abbrev Wire (I : Type) := Square Bit I
abbrev Gate (I : Type) := Square (Bit × Bit) I

variable {I : Type}

/-- Contract the middle I-wire. Input (a,z,s) denotes (a,s,z)
in the paper, while the output is (b,u,t). -/
def contract [Fintype I] (P Q : Wire I) : Gate I :=
  fun ⟨(b,u),t⟩ ⟨(a,z),s⟩ => ∑ j, P (u,j) (a,s) * Q (b,t) (z,j)

/-- Transpose only the horizontal bit. -/
def ht (W : Gate I) : Gate I :=
  fun ⟨(b,u),t⟩ ⟨(a,z),s⟩ => W ((a,u),t) ((b,z),s)

theorem ht_involutive (W : Gate I) : ht (ht W) = W := by
  apply Matrix.ext
  rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rfl

def next (i : Fin 6) : Fin 6 := i + 1

/-- Both inverse identities include the closing step of the cycle. -/
structure Certificate (I : Type) [Fintype I] [DecidableEq I] where
  P : Wire I
  Q : Wire I
  W : Fin 6 → Gate I
  pq : P * Q = 1
  qp : Q * P = 1
  start : contract P Q = W 0
  forward (i : Fin 6) : W i * ht (W (next i)) = 1
  backward (i : Fin 6) : ht (W (next i)) * W i = 1

def swapBits : Wire Bit := fun (u,j) (a,s) => if j = a ∧ u = s then 1 else 0

def pairGate : Gate Bit :=
  fun ⟨(b,u),t⟩ ⟨(a,z),s⟩ => if b = a ∧ u = s ∧ t = z then 1 else 0

theorem pair_inverse : swapBits * swapBits = 1 := by
  apply Matrix.ext
  simp only [Prod.forall, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  decide +kernel

theorem pair_square : pairGate * ht pairGate = 1 ∧ ht pairGate * pairGate = 1 := by
  constructor <;> apply Matrix.ext <;>
    simp only [Prod.forall, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> decide +kernel

def pair : Certificate Bit where
  P := swapBits
  Q := swapBits
  W := fun _ => pairGate
  pq := pair_inverse
  qp := pair_inverse
  start := by
    apply Matrix.ext
    simp only [Prod.forall, contract, Fin.sum_univ_two]
    decide +kernel
  forward _ := pair_square.1
  backward _ := pair_square.2

def bitEntry (row col : ℕ) : F := if row.testBit col then 1 else 0

abbrev Tri := Fin 3

def tripleP : Wire Tri :=
  fun (u,j) (a,s) =>
    bitEntry ([1,20,16,3,35,8].getD (2*j.val+u.val) 0) (3*a.val+s.val)

def tripleQ : Wire Tri :=
  fun (b,t) (z,j) =>
    bitEntry ([1,9,6,32,4,24].getD (3*b.val+t.val) 0) (2*j.val+z.val)

def masks : List (List ℕ) := [
  [0x001,0x201,0x102,0x110,0x11a,0x225,0x80a,0x100,0x605,0x080,0x005,0x04a],
  [0x601,0x004,0x001,0x0dc,0x0c8,0x623,0x800,0x202,0x090,0x002,0x502,0x050],
  [0x684,0x680,0x142,0x010,0x15a,0x021,0x800,0x108,0x480,0x2a4,0x280,0x048],
  [0x723,0x084,0x703,0x09c,0x088,0x003,0x818,0x522,0x080,0x100,0x400,0x058],
  [0x2a5,0x005,0x002,0x910,0x01a,0x285,0x81a,0x11a,0x204,0x604,0x404,0x040],
  [0x002,0x884,0x400,0x01c,0x008,0x421,0x81c,0x600,0x09c,0x603,0x303,0x040]]

/-- Even steps have row order (u,t) and column order (s,z).
Odd steps reverse these conventions, as inversion exchanges the spaces. -/
def tripleGate (i : Fin 6) : Gate Tri :=
  fun ⟨(b,u),t⟩ ⟨(a,z),s⟩ =>
    let row := 6*b.val + (if i.val % 2 = 0 then 3*u.val+t.val else 2*t.val+u.val)
    let col := 6*a.val + (if i.val % 2 = 0 then 2*s.val+z.val else 3*z.val+s.val)
    bitEntry ((masks.getD i.val []).getD row 0) col

set_option maxHeartbeats 8000000 in
theorem triple_forward : ∀ i : Fin 6, tripleGate i * ht (tripleGate (next i)) = 1 := by
  suffices h : ∀ (i : Fin 6) (x y : (Bit × Bit) × Tri),
      (tripleGate i * ht (tripleGate (next i))) x y = (1 : Gate Tri) x y from
    fun i => Matrix.ext (h i)
  simp only [Prod.forall, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem triple_backward : ∀ i : Fin 6, ht (tripleGate (next i)) * tripleGate i = 1 := by
  suffices h : ∀ (i : Fin 6) (x y : (Bit × Bit) × Tri),
      (ht (tripleGate (next i)) * tripleGate i) x y = (1 : Gate Tri) x y from
    fun i => Matrix.ext (h i)
  simp only [Prod.forall, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three]
  decide +kernel

def triple : Certificate Tri where
  P := tripleP
  Q := tripleQ
  W := tripleGate
  pq := by
    apply Matrix.ext
    simp only [Prod.forall, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three]
    decide +kernel
  qp := by
    apply Matrix.ext
    simp only [Prod.forall, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three]
    decide +kernel
  start := by
    apply Matrix.ext
    simp only [Prod.forall, contract, Fin.sum_univ_three]
    decide +kernel
  forward := triple_forward
  backward := triple_backward

end Square157
#print axioms Square157.triple
#print axioms Square157.pair
