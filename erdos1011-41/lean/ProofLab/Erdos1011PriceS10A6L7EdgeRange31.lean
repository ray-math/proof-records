import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange31Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange31Table : List Erdos1011PriceWitness := [
  ⟨31, 1, 10, 8, 50⟩,
  ⟨31, 2, 10, 10, 50⟩,
  ⟨31, 4, 10, 10, 50⟩,
  ⟨31, 5, 8, 10, 80⟩,
  ⟨31, 8, 10, 10, 50⟩,
  ⟨31, 9, 8, 10, 80⟩,
  ⟨31, 10, 8, 10, 80⟩,
  ⟨31, 16, 10, 8, 50⟩,
  ⟨31, 17, 8, 10, 80⟩,
  ⟨31, 18, 8, 10, 80⟩,
  ⟨31, 20, 8, 10, 80⟩,
  ⟨31, 21, 8, 10, 92⟩,
  ⟨32, 32, 0, 12, 12⟩,
  ⟨33, 1, 10, 10, 24⟩,
  ⟨33, 32, 10, 10, 24⟩,
  ⟨33, 33, 0, 12, 24⟩,
  ⟨34, 2, 10, 12, 26⟩,
  ⟨34, 32, 10, 12, 26⟩,
  ⟨34, 34, 0, 12, 24⟩,
  ⟨35, 1, 10, 10, 36⟩,
  ⟨35, 2, 10, 12, 34⟩,
  ⟨35, 32, 10, 10, 36⟩,
  ⟨35, 33, 10, 12, 48⟩,
  ⟨35, 34, 10, 12, 46⟩,
  ⟨36, 4, 10, 12, 26⟩,
  ⟨36, 32, 10, 12, 26⟩,
  ⟨36, 36, 0, 12, 24⟩,
  ⟨37, 1, 10, 10, 34⟩,
  ⟨37, 4, 10, 10, 34⟩,
  ⟨37, 5, 10, 10, 46⟩,
  ⟨37, 32, 10, 10, 34⟩,
  ⟨37, 33, 10, 10, 46⟩,
  ⟨37, 36, 8, 10, 44⟩,
  ⟨37, 37, 0, 12, 36⟩,
  ⟨38, 2, 10, 12, 38⟩,
  ⟨38, 4, 10, 12, 38⟩,
  ⟨38, 32, 10, 10, 40⟩,
  ⟨38, 34, 10, 12, 48⟩,
  ⟨38, 36, 10, 12, 48⟩,
  ⟨39, 1, 10, 10, 46⟩,
  ⟨39, 2, 10, 12, 44⟩,
  ⟨39, 4, 10, 10, 46⟩,
  ⟨39, 5, 10, 10, 68⟩,
  ⟨39, 32, 10, 8, 46⟩,
  ⟨39, 33, 10, 10, 68⟩,
  ⟨39, 34, 10, 12, 66⟩,
  ⟨39, 36, 10, 10, 66⟩,
  ⟨39, 37, 10, 12, 70⟩,
  ⟨40, 8, 10, 10, 24⟩,
  ⟨40, 32, 10, 10, 24⟩,
  ⟨40, 40, 0, 12, 24⟩,
  ⟨41, 1, 10, 10, 34⟩,
  ⟨41, 8, 10, 10, 34⟩,
  ⟨41, 9, 8, 10, 44⟩,
  ⟨41, 32, 10, 10, 34⟩,
  ⟨41, 33, 10, 10, 46⟩,
  ⟨41, 40, 10, 10, 46⟩,
  ⟨41, 41, 0, 12, 36⟩,
  ⟨42, 2, 10, 10, 34⟩,
  ⟨42, 8, 10, 10, 34⟩,
  ⟨42, 10, 10, 10, 46⟩,
  ⟨42, 32, 10, 10, 34⟩,
  ⟨42, 34, 8, 10, 44⟩,
  ⟨42, 40, 10, 10, 46⟩,
  ⟨42, 42, 0, 12, 36⟩,
  ⟨43, 1, 10, 10, 44⟩,
  ⟨43, 2, 10, 10, 44⟩,
  ⟨43, 8, 10, 8, 44⟩,
  ⟨43, 9, 10, 10, 64⟩,
  ⟨43, 10, 10, 10, 66⟩,
  ⟨43, 32, 10, 8, 44⟩,
  ⟨43, 33, 10, 10, 66⟩,
  ⟨43, 34, 10, 10, 64⟩,
  ⟨43, 40, 10, 10, 64⟩,
  ⟨43, 41, 10, 10, 68⟩,
  ⟨43, 42, 10, 10, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange31Keys : erdos1011PriceS10A6L7EdgeRange31Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange31Domain 31 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange31Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange31Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange31 {R J : Nat}
    (hR : 31 ≤ R ∧ R < 44) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange31Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange31Keys erdos1011PriceS10A6L7EdgeRange31Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange31
