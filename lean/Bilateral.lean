import Lift

/-! A finite cycle of residues gives an infinite two-sided rational
orbit. No periodicity is imposed on the rational matrices. -/
namespace Square157

section Chains

variable {X : Type}

theorem ray (P : ℕ → X → Prop) (R : X → X → Prop)
    (a : X) (ha : P 0 a)
    (step : ∀ n x, P n x → ∃ y, P (n+1) y ∧ R x y) :
    ∃ f : ℕ → X, f 0 = a ∧ (∀ n, P n (f n)) ∧ ∀ n, R (f n) (f (n+1)) := by
  let g (n : ℕ) (x : {x // P n x}) : {y // P (n+1) y} :=
    ⟨Classical.choose (step n x.val x.property),
     (Classical.choose_spec (step n x.val x.property)).1⟩
  let f : ∀ n, {x // P n x} := Nat.rec (motive := fun n => {x // P n x}) ⟨a,ha⟩ g
  refine ⟨fun n => (f n).val, by simp [f], fun n => (f n).property, fun n => ?_⟩
  simpa [f, g] using (Classical.choose_spec (step n (f n).val (f n).property)).2

theorem chain (P : ℤ → X → Prop) (R : X → X → Prop)
    (a : X) (ha : P 0 a)
    (step : ∀ n x, P n x → ∃ y, P (n+1) y ∧ R x y)
    (back : ∀ n x, P (n+1) x → ∃ y, P n y ∧ R y x) :
    ∃ f : ℤ → X, f 0 = a ∧ (∀ n, P n (f n)) ∧ ∀ n, R (f n) (f (n+1)) := by
  obtain ⟨u,hu,hpu,hru⟩ := ray (fun n => P n) R a ha (by
    intro n x hx
    exact step (n : ℤ) x hx)
  obtain ⟨v,hv,hpv,hrv⟩ := ray (fun n => P (-(n : ℤ))) (fun x y => R y x) a
    (by simpa using ha) (by
      intro n x hx
      apply back
      convert hx using 1
      omega)
  let f : ℤ → X
    | .ofNat n => u n
    | .negSucc n => v (n+1)
  have hn (n : ℕ) : f (-(n : ℤ)) = v n := by
    cases n with
    | zero => exact hu.trans hv.symm
    | succ n => rfl
  refine ⟨f, hu, ?_, ?_⟩
  · intro n
    cases n with
    | ofNat n => exact hpu n
    | negSucc n => exact hpv (n+1)
  · intro n
    cases n with
    | ofNat n => exact hru n
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, show -((n+1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega,
        hn, hn]
      exact hrv n

end Chains

def phase (n : ℤ) : Fin 6 := ⟨(n % 6).toNat, by omega⟩

theorem phase_step (n : ℤ) : phase (n+1) = next (phase n) := by
  apply Fin.ext
  simp only [next, Fin.val_add, phase]
  change ((n+1) % 6).toNat = ((n % 6).toNat + 1) % 6
  omega

variable {I : Type}

def transposeH {R : Type} (A : Big I R) : Big I R :=
  fun ⟨(b,u),t⟩ ⟨(a,z),s⟩ => A ((a,u),t) ((b,z),s)

theorem twice {R : Type} (A : Big I R) : transposeH (transposeH A) = A := rfl

theorem transpose_reduces {A : Big I ℚ} {a : Gate I} (h : Reduces A a) :
    Reduces (transposeH A) (ht a) := by
  obtain ⟨d,M,hd,rfl,hM⟩ := h
  refine ⟨d,transposeH M,hd,rfl,?_⟩
  exact congrArg transposeH hM

def Adjacent [Fintype I] [DecidableEq I] (A B : Big I ℚ) : Prop :=
  A * transposeH B = 1 ∧ transposeH B * A = 1


/-- Lifting a cycle in characteristic two uses only its inverse
identities. At each negative step the transpose comes first. -/
theorem lift_cycle [Fintype I] [DecidableEq I]
    (W : Fin 6 → Gate I)
    (hW : ∀ i, W i * ht (W (next i)) = 1 ∧ ht (W (next i)) * W i = 1)
    (A : Big I ℚ) (h : Reduces A (W 0)) :
    ∃ V : ℤ → Big I ℚ, V 0 = A ∧
      (∀ n, Reduces (V n) (W (phase n))) ∧ ∀ n, Adjacent (V n) (V (n+1)) := by
  apply chain (fun n B => Reduces B (W (phase n))) Adjacent A h
  · intro n B hB
    rw [phase_step]
    obtain ⟨D,hD,h1,h2⟩ := inverse_lift hB (hW (phase n)).1
    refine ⟨transposeH D, ?_, h1, h2⟩
    exact transpose_reduces hD
  · intro n B hB
    rw [phase_step] at hB
    obtain ⟨D,hD,h1,h2⟩ := inverse_lift (transpose_reduces hB) (hW (phase n)).2
    exact ⟨D,hD,h2,h1⟩

end Square157
#print axioms Square157.lift_cycle
