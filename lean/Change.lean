import Bilateral

/-! The register construction for every original lift and every
finite remote register, starting from entrywise hypotheses. -/
namespace Square157

variable {I J : Type}

/-- A rational entry has an odd denominator and residue a. -/
def Entry (x : ℚ) (a : F) : Prop :=
  ∃ d m : ℤ, (d : F) = 1 ∧ (m : F) = a ∧ (d : ℚ) * x = m

theorem common_denominator [Fintype I] [DecidableEq I] (A : QM I) (a : FM I)
    (h : ∀ i j, Entry (A i j) (a i j)) : Reduces A a := by
  have hh : ∀ x : I × I, ∃ d m : ℤ, (d : F) = 1 ∧
      (m : F) = a x.1 x.2 ∧ (d : ℚ) * A x.1 x.2 = m :=
    fun x => h x.1 x.2
  choose d m hd hm he using hh
  let D := ∏ x, d x
  let B := fun i j => ∏ x ∈ Finset.univ.erase (i,j), d x
  have hb (i j : I) : (B i j : F) = 1 := by
    simp [B, Int.cast_prod, hd]
  have hd' (i j : I) : D = B i j * d (i,j) :=
    (Finset.prod_erase_mul Finset.univ d (Finset.mem_univ (i,j))).symm
  refine ⟨D, fun i j => B i j * m (i,j), ?_, ?_, ?_⟩
  · simp [D, Int.cast_prod, hd]
  · apply Matrix.ext
    intro i j
    change ((B i j * m (i,j) : ℤ) : F) = a i j
    simp [hb, hm]
  · apply Matrix.ext
    intro i j
    change (D : ℚ) * A i j = ((B i j * m (i,j) : ℤ) : ℚ)
    rw [hd' i j, Int.cast_mul, Int.cast_mul, mul_assoc, he (i,j)]


theorem woven_scale [Fintype I] (P Q : Small I ℚ) (C : QM (I × J)) (d : ℚ) :
    d • woven P Q C = woven P Q (d • C) := by
  apply Matrix.ext
  rintro ⟨⟨b,u⟩,t,η⟩ ⟨⟨a,z⟩,s,ξ⟩
  simp only [Matrix.smul_apply, woven, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

theorem woven_lift [Fintype I] [DecidableEq I] [DecidableEq J]
    (P Q : Wire I) {C : QM (I × J)} (hC : Reduces C 1) :
    Reduces (woven (rat (intWire P)) (rat (intWire Q)) C)
      (amplify J (contract P Q)) := by
  obtain ⟨d,M,hd,hM,hc⟩ := hC
  refine ⟨d,woven (intWire P) (intWire Q) M,hd,woven_reduction P Q M hM,?_⟩
  rw [woven_scale, hc]
  exact (cast_woven (intWire P) (intWire Q) M).symm

theorem wire_values (P : Wire I) (x y : Bit × I) :
    intWire P x y = 0 ∨ intWire P x y = 1 := by
  have h := ZMod.val_lt (P x y)
  change ((P x y).val : ℤ) = 0 ∨ ((P x y).val : ℤ) = 1
  omega

theorem arbitrary_remote [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (c : Certificate I) (C : QM (I × J))
    (hC : ∀ x y, Entry (C x y) ((1 : FM (I × J)) x y)) :
    ∃ V : ℤ → Big (I × J) ℚ,
      V 0 = woven (rat (intWire c.P)) (rat (intWire c.Q)) C ∧
      (∀ n, Reduces (V n) (amplify J (c.W (phase n)))) ∧
      ∀ n, Adjacent (V n) (V (n+1)) := by
  apply lift_cycle (fun i => amplify J (c.W i)) (remote_cycle c)
  rw [← c.start]
  exact woven_lift c.P c.Q (common_denominator C 1 hC)


/-- Main finite-algebra statement of the change of register. For each
q the two integral maps work simultaneously for all r and all lifts C.
The rational orbit extends in both directions, and its reduction has
period dividing six. -/
theorem register_change (q : ℕ) (hq : 2 ≤ q) :
    ∃ (P Q : Small (Fin q) ℤ) (W : Fin 6 → Gate (Fin q)),
      (∀ x y, P x y = 0 ∨ P x y = 1) ∧
      (∀ x y, Q x y = 0 ∨ Q x y = 1) ∧
      red P * red Q = 1 ∧ red Q * red P = 1 ∧
      contract (red P) (red Q) = W 0 ∧
      (∀ i, W i * ht (W (next i)) = 1 ∧ ht (W (next i)) * W i = 1) ∧
      ∀ (r : ℕ) (C : QM (Fin q × Fin r)),
        (∀ x y, Entry (C x y) ((1 : FM (Fin q × Fin r)) x y)) →
        ∃ V : ℤ → Big (Fin q × Fin r) ℚ,
          V 0 = woven (rat P) (rat Q) C ∧
          (∀ n, Reduces (V n) (amplify (Fin r) (W (phase n)))) ∧
          ∀ n, V n * transposeH (V (n+1)) = 1 ∧
            transposeH (V (n+1)) * V n = 1 := by
  obtain ⟨c⟩ := all_alphabets q hq
  refine ⟨intWire c.P, intWire c.Q, c.W, wire_values c.P, wire_values c.Q,
    ?_, ?_, ?_, fun i => ⟨c.forward i, c.backward i⟩, ?_⟩
  · unfold red
    rw [cast_wire, cast_wire, c.pq]
  · unfold red
    rw [cast_wire, cast_wire, c.qp]
  · unfold red
    rw [cast_wire, cast_wire, c.start]
  · intro r C hC
    exact arbitrary_remote c C hC

end Square157
#print axioms Square157.common_denominator
#print axioms Square157.arbitrary_remote
#print axioms Square157.register_change
