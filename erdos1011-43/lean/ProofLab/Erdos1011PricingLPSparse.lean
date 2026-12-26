import ProofLab.Erdos1011PricingLPLeaf

/- Keep only the rows actually used by a Farkas certificate. The inclusion
   must be proved in Lean; sparse compression is not a trusted assumption. -/

def erdos1011LPSelectRowsAux : List Erdos1011Row → List Nat → Nat → List Erdos1011Row
  | [], _, _ => []
  | _, [], _ => []
  | r :: rs, i :: is, j =>
    if i = j then r :: erdos1011LPSelectRowsAux rs is (j + 1)
    else erdos1011LPSelectRowsAux rs (i :: is) (j + 1)

def erdos1011LPSelectRows (rows : List Erdos1011Row) (indices : List Nat) :
    List Erdos1011Row := erdos1011LPSelectRowsAux rows indices 0

theorem erdos1011_lp_selectRowsAux_mem (rows : List Erdos1011Row)
    (indices : List Nat) (j : Nat) {r : Erdos1011Row}
    (hr : r ∈ erdos1011LPSelectRowsAux rows indices j) : r ∈ rows := by
  induction rows generalizing indices j with
  | nil => simp [erdos1011LPSelectRowsAux] at hr
  | cons a rs ih =>
    cases indices with
    | nil => simp [erdos1011LPSelectRowsAux] at hr
    | cons i is =>
      simp only [erdos1011LPSelectRowsAux] at hr
      split at hr
      · rcases List.mem_cons.mp hr with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem a (ih is (j + 1) h)
      · exact List.mem_cons_of_mem a (ih (i :: is) (j + 1) hr)

theorem erdos1011_lp_selectRows_mem (rows : List Erdos1011Row)
    (indices : List Nat) {r : Erdos1011Row}
    (hr : r ∈ erdos1011LPSelectRows rows indices) : r ∈ rows :=
  erdos1011_lp_selectRowsAux_mem rows indices 0 hr

theorem erdos1011_lp_leaf_infeasible_subset
    {rows sparse branch : List Erdos1011Row}
    (hsub : ∀ r ∈ sparse, r ∈ rows)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry)
    (hcheck : erdos1011FarkasCheckTree 12 (sparse ++ branch)
      erdos1011LPUb cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ rows ++ branch, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ rows ++ branch, ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  have hmem : ∀ r ∈ sparse ++ branch, r ∈ rows ++ branch := by
    intro r hr
    rw [List.mem_append] at hr ⊢
    exact hr.imp (hsub r) id
  exact erdos1011_lp_leaf_infeasible_rows sparse branch cert bcert hcheck x
    (fun r hr => hrows r (hmem r hr)) hbounds
    (fun r hr => hidx r (hmem r hr))

#print axioms erdos1011_lp_selectRows_mem
#print axioms erdos1011_lp_leaf_infeasible_subset
