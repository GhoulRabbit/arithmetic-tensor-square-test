import Blocks

/-! Adding a remote register and evaluating the two-end contraction. -/
namespace Square157

variable {I J : Type}

/-- Identity amplification on the remote register. -/
def amplify (J : Type) [DecidableEq J] (W : Gate I) : Gate (I × J) :=
  fun (b,t,η) (a,s,ξ) => if η = ξ then W (b,t) (a,s) else 0

theorem amplify_ht [DecidableEq J] (W : Gate I) :
    ht (amplify J W) = amplify J (ht W) := rfl

theorem amplify_one [DecidableEq I] [DecidableEq J] :
    amplify J (1 : Gate I) = 1 := by
  apply Matrix.ext
  rintro ⟨b,t,η⟩ ⟨a,s,ξ⟩
  by_cases h : η = ξ <;> simp [amplify, Matrix.one_apply, h]

theorem amplify_mul [Fintype I] [Fintype J] [DecidableEq J] (M N : Gate I) :
    amplify J M * amplify J N = amplify J (M * N) := by
  apply Matrix.ext
  rintro ⟨b,t,η⟩ ⟨a,s,ξ⟩
  by_cases h : η = ξ
  · subst ξ
    simp [amplify, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
  · simp [amplify, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, h]

abbrev ArraySq (I R : Type) := Matrix I I R
abbrev Big (I R : Type) := ArraySq ((Bit × Bit) × I) R
abbrev Small (I R : Type) := ArraySq (Bit × I) R

/-- Attach the two end maps P and Q to an arbitrary crossing C.
The order of the six boundary indices is b,u,t,η and a,z,s,ξ. -/
def woven {R : Type} [CommSemiring R] [Fintype I] (P Q : Small I R)
    (C : ArraySq (I × J) R) : Big (I × J) R :=
  fun ⟨(b,u),t,η⟩ ⟨(a,z),s,ξ⟩ =>
    ∑ j, ∑ k, Q (b,t) (z,k) * C (k,η) (j,ξ) * P (u,j) (a,s)

theorem woven_one [Fintype I] [DecidableEq I] [DecidableEq J] (P Q : Wire I) :
    woven P Q (1 : ArraySq (I × J) F) = amplify J (contract P Q) := by
  apply Matrix.ext
  rintro ⟨⟨b,u⟩,t,η⟩ ⟨⟨a,z⟩,s,ξ⟩
  by_cases h : η = ξ
  · simp [woven, contract, amplify, Matrix.one_apply, h, ite_mul, mul_ite, mul_comm]
  · simp [woven, contract, amplify, Matrix.one_apply, h]

def intWire (M : Wire I) : Small I ℤ :=
  fun x y => (M x y).val


theorem cast_woven {R : Type} [CommRing R] [Fintype I]
    (P Q : Small I ℤ) (C : ArraySq (I × J) ℤ) :
    (woven P Q C).map ((↑) : ℤ → R) =
      woven (P.map ((↑) : ℤ → R)) (Q.map ((↑) : ℤ → R)) (C.map ((↑) : ℤ → R)) := by
  apply Matrix.ext
  rintro ⟨⟨b,u⟩,t,η⟩ ⟨⟨a,z⟩,s,ξ⟩
  simp [woven, Int.cast_sum]

theorem cast_wire (M : Wire I) :
    (intWire M).map ((↑) : ℤ → F) = M := by
  apply Matrix.ext
  intro i j
  simp [intWire, ZMod.natCast_zmod_val]

theorem woven_reduction [Fintype I] [DecidableEq I] [DecidableEq J]
    (P Q : Wire I) (C : ArraySq (I × J) ℤ) (hC : C.map ((↑) : ℤ → F) = 1) :
    (woven (intWire P) (intWire Q) C).map ((↑) : ℤ → F) =
      amplify J (contract P Q) := by
  rw [cast_woven, cast_wire, cast_wire, hC, woven_one]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem remote_cycle (c : Certificate I) (i : Fin 6) :
    amplify J (c.W i) * ht (amplify J (c.W (next i))) = 1 ∧
    ht (amplify J (c.W (next i))) * amplify J (c.W i) = 1 := by
  rw [amplify_ht, amplify_mul, amplify_mul, c.forward, c.backward, amplify_one]
  exact ⟨rfl, rfl⟩

end Square157
#print axioms Square157.woven_reduction
#print axioms Square157.remote_cycle
