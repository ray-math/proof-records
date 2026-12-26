import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 12, 12⟩,
  ⟨2, 2, 0, 12, 12⟩,
  ⟨3, 1, 10, 12, 26⟩,
  ⟨3, 2, 10, 12, 26⟩,
  ⟨4, 4, 0, 12, 12⟩,
  ⟨5, 1, 10, 10, 24⟩,
  ⟨5, 4, 10, 10, 24⟩,
  ⟨5, 5, 0, 12, 24⟩,
  ⟨6, 2, 10, 12, 26⟩,
  ⟨6, 4, 10, 12, 26⟩,
  ⟨7, 1, 10, 10, 38⟩,
  ⟨7, 2, 10, 12, 36⟩,
  ⟨7, 4, 10, 10, 38⟩,
  ⟨7, 5, 10, 12, 48⟩,
  ⟨8, 8, 0, 12, 12⟩,
  ⟨9, 1, 10, 10, 24⟩,
  ⟨9, 8, 10, 10, 24⟩,
  ⟨9, 9, 0, 12, 24⟩,
  ⟨10, 2, 10, 10, 24⟩,
  ⟨10, 8, 10, 10, 24⟩,
  ⟨10, 10, 0, 12, 24⟩,
  ⟨11, 1, 10, 10, 34⟩,
  ⟨11, 2, 10, 10, 34⟩,
  ⟨11, 8, 10, 8, 34⟩,
  ⟨11, 9, 10, 10, 46⟩,
  ⟨11, 10, 10, 10, 46⟩,
  ⟨12, 4, 10, 12, 26⟩,
  ⟨12, 8, 10, 12, 26⟩,
  ⟨13, 1, 10, 8, 34⟩,
  ⟨13, 4, 10, 10, 34⟩,
  ⟨13, 5, 10, 10, 46⟩,
  ⟨13, 8, 10, 10, 34⟩,
  ⟨13, 9, 10, 10, 46⟩,
  ⟨14, 2, 10, 10, 38⟩,
  ⟨14, 4, 10, 12, 36⟩,
  ⟨14, 8, 10, 10, 38⟩,
  ⟨14, 10, 10, 12, 48⟩,
  ⟨15, 1, 10, 8, 44⟩,
  ⟨15, 2, 10, 10, 44⟩,
  ⟨15, 4, 10, 10, 44⟩,
  ⟨15, 5, 10, 10, 66⟩,
  ⟨15, 8, 10, 8, 44⟩,
  ⟨15, 9, 10, 10, 66⟩,
  ⟨15, 10, 10, 10, 66⟩]

theorem erdos1011PriceS9A6L5EdgeRange0Keys : erdos1011PriceS9A6L5EdgeRange0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange0Domain 0 16 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange0Keys erdos1011PriceS9A6L5EdgeRange0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange0
