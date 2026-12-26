import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range31Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range31Table : List Erdos1011PriceWitness := [
  ⟨31, 1, 8, 6, 40⟩,
  ⟨31, 2, 8, 8, 40⟩,
  ⟨31, 4, 8, 8, 40⟩,
  ⟨31, 5, 8, 8, 66⟩,
  ⟨31, 8, 8, 8, 40⟩,
  ⟨31, 9, 8, 8, 66⟩,
  ⟨31, 10, 6, 10, 66⟩,
  ⟨31, 16, 8, 6, 40⟩,
  ⟨31, 17, 8, 8, 64⟩,
  ⟨31, 18, 8, 8, 66⟩,
  ⟨31, 20, 8, 8, 66⟩,
  ⟨31, 21, 6, 10, 78⟩,
  ⟨32, 32, 0, 10, 10⟩,
  ⟨33, 1, 10, 10, 20⟩,
  ⟨33, 32, 10, 10, 20⟩,
  ⟨33, 33, 0, 10, 20⟩,
  ⟨34, 2, 10, 10, 20⟩,
  ⟨34, 32, 10, 10, 20⟩,
  ⟨34, 34, 0, 10, 20⟩,
  ⟨35, 1, 8, 10, 30⟩,
  ⟨35, 2, 8, 10, 30⟩,
  ⟨35, 32, 10, 8, 28⟩,
  ⟨35, 33, 8, 10, 40⟩,
  ⟨35, 34, 8, 10, 40⟩,
  ⟨36, 4, 10, 10, 20⟩,
  ⟨36, 32, 10, 10, 20⟩,
  ⟨36, 36, 0, 10, 20⟩,
  ⟨37, 1, 10, 8, 28⟩,
  ⟨37, 4, 8, 8, 30⟩,
  ⟨37, 5, 8, 10, 40⟩,
  ⟨37, 32, 8, 10, 28⟩,
  ⟨37, 33, 8, 10, 38⟩,
  ⟨37, 36, 8, 10, 36⟩,
  ⟨37, 37, 0, 10, 30⟩,
  ⟨38, 2, 10, 10, 30⟩,
  ⟨38, 4, 10, 10, 30⟩,
  ⟨38, 32, 10, 8, 30⟩,
  ⟨38, 34, 10, 10, 40⟩,
  ⟨38, 36, 8, 10, 40⟩,
  ⟨39, 1, 8, 8, 38⟩,
  ⟨39, 2, 8, 10, 36⟩,
  ⟨39, 4, 8, 8, 38⟩,
  ⟨39, 5, 8, 10, 56⟩,
  ⟨39, 32, 8, 8, 38⟩,
  ⟨39, 33, 8, 8, 56⟩,
  ⟨39, 34, 8, 10, 54⟩,
  ⟨39, 36, 8, 8, 54⟩,
  ⟨39, 37, 8, 10, 58⟩,
  ⟨40, 8, 8, 8, 20⟩,
  ⟨40, 32, 8, 8, 20⟩,
  ⟨40, 40, 0, 10, 20⟩,
  ⟨41, 1, 8, 10, 28⟩,
  ⟨41, 8, 8, 8, 30⟩,
  ⟨41, 9, 8, 10, 36⟩,
  ⟨41, 32, 10, 8, 28⟩,
  ⟨41, 33, 8, 10, 38⟩,
  ⟨41, 40, 8, 10, 40⟩,
  ⟨41, 41, 0, 10, 30⟩,
  ⟨42, 2, 8, 8, 28⟩,
  ⟨42, 8, 8, 8, 28⟩,
  ⟨42, 10, 8, 8, 38⟩,
  ⟨42, 32, 8, 8, 28⟩,
  ⟨42, 34, 8, 8, 36⟩,
  ⟨42, 40, 8, 8, 38⟩,
  ⟨42, 42, 0, 10, 30⟩,
  ⟨43, 1, 8, 10, 36⟩,
  ⟨43, 2, 8, 8, 38⟩,
  ⟨43, 8, 8, 6, 38⟩,
  ⟨43, 9, 8, 8, 54⟩,
  ⟨43, 10, 8, 8, 56⟩,
  ⟨43, 32, 8, 8, 38⟩,
  ⟨43, 33, 8, 10, 54⟩,
  ⟨43, 34, 8, 8, 54⟩,
  ⟨43, 40, 8, 8, 54⟩,
  ⟨43, 41, 8, 10, 56⟩,
  ⟨43, 42, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range31Keys : erdos1011PriceS10A5L9Range31Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range31Domain 31 13 := by decide +kernel

theorem erdos1011PriceS10A5L9Range31Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range31Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range31 {R J : Nat}
    (hR : 31 ≤ R ∧ R < 44) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range31Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range31Keys erdos1011PriceS10A5L9Range31Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range31
