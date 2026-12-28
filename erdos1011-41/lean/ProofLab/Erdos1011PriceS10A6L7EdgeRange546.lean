import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange546Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange546Table : List Erdos1011PriceWitness := [
  ⟨546, 2, 10, 10, 34⟩,
  ⟨546, 32, 10, 10, 34⟩,
  ⟨546, 34, 10, 10, 44⟩,
  ⟨546, 512, 10, 12, 32⟩,
  ⟨546, 514, 8, 12, 44⟩,
  ⟨546, 544, 8, 12, 44⟩,
  ⟨546, 546, 0, 12, 36⟩,
  ⟨547, 1, 10, 8, 42⟩,
  ⟨547, 2, 10, 10, 42⟩,
  ⟨547, 32, 10, 8, 40⟩,
  ⟨547, 33, 10, 10, 62⟩,
  ⟨547, 34, 10, 10, 62⟩,
  ⟨547, 512, 8, 10, 42⟩,
  ⟨547, 513, 8, 10, 60⟩,
  ⟨547, 514, 8, 12, 58⟩,
  ⟨547, 544, 8, 10, 60⟩,
  ⟨547, 545, 8, 12, 64⟩,
  ⟨547, 546, 8, 12, 62⟩,
  ⟨548, 4, 10, 10, 34⟩,
  ⟨548, 32, 10, 10, 34⟩,
  ⟨548, 36, 10, 10, 44⟩,
  ⟨548, 512, 10, 12, 32⟩,
  ⟨548, 516, 8, 12, 44⟩,
  ⟨548, 544, 8, 12, 44⟩,
  ⟨548, 548, 0, 12, 36⟩,
  ⟨549, 1, 10, 8, 42⟩,
  ⟨549, 4, 10, 8, 44⟩,
  ⟨549, 5, 10, 8, 64⟩,
  ⟨549, 32, 10, 8, 44⟩,
  ⟨549, 33, 10, 8, 64⟩,
  ⟨549, 36, 10, 8, 64⟩,
  ⟨549, 37, 10, 10, 64⟩,
  ⟨549, 512, 8, 12, 40⟩,
  ⟨549, 513, 8, 10, 60⟩,
  ⟨549, 516, 8, 12, 58⟩,
  ⟨549, 517, 8, 12, 62⟩,
  ⟨549, 544, 8, 12, 58⟩,
  ⟨549, 545, 8, 12, 62⟩,
  ⟨549, 548, 6, 12, 58⟩,
  ⟨549, 549, 0, 12, 48⟩,
  ⟨550, 2, 10, 10, 40⟩,
  ⟨550, 4, 10, 10, 40⟩,
  ⟨550, 32, 10, 8, 40⟩,
  ⟨550, 34, 10, 10, 60⟩,
  ⟨550, 36, 10, 10, 60⟩,
  ⟨550, 512, 10, 10, 40⟩,
  ⟨550, 514, 8, 10, 62⟩,
  ⟨550, 516, 8, 10, 62⟩,
  ⟨550, 544, 8, 10, 62⟩,
  ⟨550, 546, 8, 12, 64⟩,
  ⟨550, 548, 8, 12, 64⟩,
  ⟨551, 1, 10, 8, 48⟩,
  ⟨551, 2, 8, 10, 48⟩,
  ⟨551, 4, 8, 8, 50⟩,
  ⟨551, 5, 8, 8, 76⟩,
  ⟨551, 32, 10, 6, 48⟩,
  ⟨551, 33, 8, 8, 76⟩,
  ⟨551, 34, 8, 10, 74⟩,
  ⟨551, 36, 8, 8, 74⟩,
  ⟨551, 37, 8, 10, 86⟩,
  ⟨551, 512, 8, 10, 48⟩,
  ⟨551, 513, 8, 10, 74⟩,
  ⟨551, 514, 8, 10, 74⟩,
  ⟨551, 516, 8, 10, 74⟩,
  ⟨551, 517, 8, 10, 86⟩,
  ⟨551, 544, 8, 10, 74⟩,
  ⟨551, 545, 8, 10, 86⟩,
  ⟨551, 546, 8, 10, 86⟩,
  ⟨551, 548, 8, 10, 84⟩,
  ⟨551, 549, 8, 10, 84⟩,
  ⟨552, 8, 10, 8, 36⟩,
  ⟨552, 32, 10, 8, 36⟩,
  ⟨552, 40, 10, 10, 46⟩,
  ⟨552, 512, 8, 12, 32⟩,
  ⟨552, 520, 8, 12, 42⟩,
  ⟨552, 544, 8, 12, 42⟩,
  ⟨552, 552, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange546Keys : erdos1011PriceS10A6L7EdgeRange546Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange546Domain 546 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange546Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange546Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange546 {R J : Nat}
    (hR : 546 ≤ R ∧ R < 553) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange546Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange546Keys erdos1011PriceS10A6L7EdgeRange546Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange546
