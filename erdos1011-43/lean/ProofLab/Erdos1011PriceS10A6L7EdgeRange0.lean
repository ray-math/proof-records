import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 12, 12⟩,
  ⟨2, 2, 0, 12, 12⟩,
  ⟨3, 1, 10, 12, 28⟩,
  ⟨3, 2, 10, 12, 28⟩,
  ⟨4, 4, 0, 12, 12⟩,
  ⟨5, 1, 10, 10, 24⟩,
  ⟨5, 4, 10, 10, 24⟩,
  ⟨5, 5, 0, 12, 24⟩,
  ⟨6, 2, 10, 12, 28⟩,
  ⟨6, 4, 10, 12, 28⟩,
  ⟨7, 1, 10, 10, 40⟩,
  ⟨7, 2, 10, 12, 36⟩,
  ⟨7, 4, 10, 10, 40⟩,
  ⟨7, 5, 10, 12, 50⟩,
  ⟨8, 8, 0, 12, 12⟩,
  ⟨9, 1, 10, 12, 26⟩,
  ⟨9, 8, 10, 12, 26⟩,
  ⟨9, 9, 0, 12, 24⟩,
  ⟨10, 2, 10, 10, 24⟩,
  ⟨10, 8, 10, 10, 24⟩,
  ⟨10, 10, 0, 12, 24⟩,
  ⟨11, 1, 10, 12, 34⟩,
  ⟨11, 2, 10, 10, 36⟩,
  ⟨11, 8, 10, 10, 36⟩,
  ⟨11, 9, 10, 12, 46⟩,
  ⟨11, 10, 10, 12, 48⟩,
  ⟨12, 4, 10, 12, 28⟩,
  ⟨12, 8, 10, 12, 28⟩,
  ⟨13, 1, 10, 10, 36⟩,
  ⟨13, 4, 10, 10, 36⟩,
  ⟨13, 5, 10, 12, 48⟩,
  ⟨13, 8, 10, 12, 34⟩,
  ⟨13, 9, 10, 12, 46⟩,
  ⟨14, 2, 10, 10, 40⟩,
  ⟨14, 4, 10, 12, 36⟩,
  ⟨14, 8, 10, 10, 40⟩,
  ⟨14, 10, 10, 12, 50⟩,
  ⟨15, 1, 10, 10, 44⟩,
  ⟨15, 2, 10, 10, 44⟩,
  ⟨15, 4, 10, 10, 44⟩,
  ⟨15, 5, 10, 12, 66⟩,
  ⟨15, 8, 10, 10, 44⟩,
  ⟨15, 9, 10, 10, 66⟩,
  ⟨15, 10, 10, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange0Keys : erdos1011PriceS10A6L7EdgeRange0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange0Domain 0 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange0Keys erdos1011PriceS10A6L7EdgeRange0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange0
