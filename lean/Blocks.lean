import Register

/-! A disjoint union of alphabets gives a new certificate. -/
namespace Square157

variable {A I J : Type}

def blocks (M : Square A I) (N : Square A J) : Square A (I ⊕ J) :=
  fun (a,x) (b,y) =>
    match x, y with
    | .inl s, .inl t => M (a,s) (b,t)
    | .inr s, .inr t => N (a,s) (b,t)
    | _, _ => 0

theorem blocks_ht (M : Gate I) (N : Gate J) :
    ht (blocks M N) = blocks (ht M) (ht N) := by
  apply Matrix.ext
  rintro ⟨⟨b,u⟩,t⟩ ⟨⟨a,z⟩,s⟩
  cases t <;> cases s <;> rfl

theorem blocks_one [DecidableEq I] [DecidableEq J] [DecidableEq A] :
    blocks (1 : Square A I) (1 : Square A J) = 1 := by
  apply Matrix.ext
  rintro ⟨a,t⟩ ⟨b,s⟩
  cases t <;> cases s <;> simp [blocks, Matrix.one_apply]

theorem blocks_mul [Fintype A] [Fintype I] [Fintype J]
    (M M' : Square A I) (N N' : Square A J) :
    blocks M N * blocks M' N' = blocks (M * M') (N * N') := by
  apply Matrix.ext
  rintro ⟨a,t⟩ ⟨b,s⟩
  cases t <;> cases s <;>
    simp [blocks, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem blocks_contract [Fintype I] [Fintype J]
    (P Q : Wire I) (P' Q' : Wire J) :
    contract (blocks P P') (blocks Q Q') = blocks (contract P Q) (contract P' Q') := by
  apply Matrix.ext
  rintro ⟨⟨b,u⟩,t⟩ ⟨⟨a,z⟩,s⟩
  cases t <;> cases s <;>
    simp [contract, blocks, Fintype.sum_sum_type]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def combine (c : Certificate I) (d : Certificate J) : Certificate (I ⊕ J) where
  P := blocks c.P d.P
  Q := blocks c.Q d.Q
  W i := blocks (c.W i) (d.W i)
  pq := by rw [blocks_mul, c.pq, d.pq, blocks_one]
  qp := by rw [blocks_mul, c.qp, d.qp, blocks_one]
  start := by rw [blocks_contract, c.start, d.start]
  forward i := by rw [blocks_ht, blocks_mul, c.forward, d.forward, blocks_one]
  backward i := by rw [blocks_ht, blocks_mul, c.backward, d.backward, blocks_one]


/-- Relabel the I-register, keeping the bits fixed. -/
def rename (e : J ≃ I) (M : Square A I) : Square A J :=
  fun (a,s) (b,t) => M (a,e s) (b,e t)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem rename_ht (e : J ≃ I) (M : Gate I) :
    ht (rename e M) = rename e (ht M) := rfl

omit [Fintype I] [Fintype J] in
theorem rename_one [DecidableEq A] (e : J ≃ I) :
    rename e (1 : Square A I) = 1 := by
  apply Matrix.ext
  rintro ⟨a,t⟩ ⟨b,s⟩
  simp [rename, Matrix.one_apply]

omit [DecidableEq I] [DecidableEq J] in
theorem rename_mul [Fintype A] (e : J ≃ I) (M N : Square A I) :
    rename e M * rename e N = rename e (M * N) := by
  apply Matrix.ext
  rintro ⟨a,t⟩ ⟨b,s⟩
  simp only [rename, Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl A) e) _ _ (fun _ => rfl)

omit [DecidableEq I] [DecidableEq J] in
theorem rename_contract (e : J ≃ I) (P Q : Wire I) :
    contract (rename e P) (rename e Q) = rename e (contract P Q) := by
  apply Matrix.ext
  rintro ⟨⟨b,u⟩,t⟩ ⟨⟨a,z⟩,s⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def transport (e : J ≃ I) (c : Certificate I) : Certificate J where
  P := rename e c.P
  Q := rename e c.Q
  W i := rename e (c.W i)
  pq := by rw [rename_mul, c.pq, rename_one]
  qp := by rw [rename_mul, c.qp, rename_one]
  start := by rw [rename_contract, c.start]
  forward i := by rw [rename_ht, rename_mul, c.forward, rename_one]
  backward i := by rw [rename_ht, rename_mul, c.backward, rename_one]

noncomputable def addPair (n : ℕ) (c : Certificate (Fin n)) : Certificate (Fin (n+2)) :=
  transport (Fintype.equivFinOfCardEq (α := Fin n ⊕ Bit)
    (by simp [Bit])).symm (combine c pair)

/-- Every alphabet of size at least two is a sum of pairs and at most one triple. -/
noncomputable def make : (n : ℕ) → Certificate (Fin (n+2))
  | 0 => pair
  | 1 => triple
  | n+2 => addPair (n+2) (make n)

theorem all_alphabets (q : ℕ) (hq : 2 ≤ q) :
    Nonempty (Certificate (Fin q)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm]
  exact ⟨make n⟩

end Square157
#print axioms Square157.all_alphabets
