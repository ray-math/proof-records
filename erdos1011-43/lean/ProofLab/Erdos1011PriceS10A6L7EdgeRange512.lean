import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange512Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange512Table : List Erdos1011PriceWitness := [
  ⟨512, 512, 0, 12, 12⟩,
  ⟨513, 1, 10, 10, 28⟩,
  ⟨513, 512, 10, 12, 22⟩,
  ⟨513, 513, 0, 12, 24⟩,
  ⟨514, 2, 10, 10, 28⟩,
  ⟨514, 512, 10, 12, 22⟩,
  ⟨514, 514, 0, 12, 24⟩,
  ⟨515, 1, 10, 10, 32⟩,
  ⟨515, 2, 10, 10, 32⟩,
  ⟨515, 512, 10, 10, 32⟩,
  ⟨515, 513, 10, 12, 44⟩,
  ⟨515, 514, 10, 12, 44⟩,
  ⟨516, 4, 10, 10, 28⟩,
  ⟨516, 512, 10, 12, 22⟩,
  ⟨516, 516, 0, 12, 24⟩,
  ⟨517, 1, 10, 8, 36⟩,
  ⟨517, 4, 10, 8, 36⟩,
  ⟨517, 5, 10, 10, 46⟩,
  ⟨517, 512, 8, 12, 32⟩,
  ⟨517, 513, 8, 12, 42⟩,
  ⟨517, 516, 8, 12, 42⟩,
  ⟨517, 517, 0, 12, 36⟩,
  ⟨518, 2, 10, 10, 32⟩,
  ⟨518, 4, 10, 10, 32⟩,
  ⟨518, 512, 10, 10, 32⟩,
  ⟨518, 514, 10, 12, 44⟩,
  ⟨518, 516, 10, 12, 44⟩,
  ⟨519, 1, 10, 8, 40⟩,
  ⟨519, 2, 10, 10, 40⟩,
  ⟨519, 4, 10, 8, 40⟩,
  ⟨519, 5, 10, 10, 60⟩,
  ⟨519, 512, 10, 10, 40⟩,
  ⟨519, 513, 8, 10, 62⟩,
  ⟨519, 514, 8, 12, 60⟩,
  ⟨519, 516, 8, 10, 62⟩,
  ⟨519, 517, 8, 12, 66⟩,
  ⟨520, 8, 10, 10, 28⟩,
  ⟨520, 512, 10, 12, 22⟩,
  ⟨520, 520, 0, 12, 24⟩,
  ⟨521, 1, 10, 10, 34⟩,
  ⟨521, 8, 10, 10, 34⟩,
  ⟨521, 9, 10, 10, 44⟩,
  ⟨521, 512, 10, 12, 32⟩,
  ⟨521, 513, 8, 12, 44⟩,
  ⟨521, 520, 8, 12, 44⟩,
  ⟨521, 521, 0, 12, 36⟩,
  ⟨522, 2, 10, 8, 36⟩,
  ⟨522, 8, 10, 8, 36⟩,
  ⟨522, 10, 10, 10, 46⟩,
  ⟨522, 512, 8, 12, 32⟩,
  ⟨522, 514, 8, 12, 42⟩,
  ⟨522, 520, 8, 12, 42⟩,
  ⟨522, 522, 0, 12, 36⟩,
  ⟨523, 1, 10, 10, 42⟩,
  ⟨523, 2, 10, 8, 42⟩,
  ⟨523, 8, 10, 8, 40⟩,
  ⟨523, 9, 10, 10, 62⟩,
  ⟨523, 10, 10, 10, 62⟩,
  ⟨523, 512, 8, 10, 42⟩,
  ⟨523, 513, 8, 12, 58⟩,
  ⟨523, 514, 8, 10, 60⟩,
  ⟨523, 520, 8, 10, 60⟩,
  ⟨523, 521, 8, 12, 62⟩,
  ⟨523, 522, 8, 12, 64⟩,
  ⟨524, 4, 10, 10, 32⟩,
  ⟨524, 8, 10, 10, 32⟩,
  ⟨524, 512, 10, 10, 32⟩,
  ⟨524, 516, 10, 12, 44⟩,
  ⟨524, 520, 10, 12, 44⟩,
  ⟨525, 1, 10, 8, 40⟩,
  ⟨525, 4, 10, 8, 42⟩,
  ⟨525, 5, 10, 10, 62⟩,
  ⟨525, 8, 10, 10, 42⟩,
  ⟨525, 9, 10, 10, 62⟩,
  ⟨525, 512, 8, 10, 42⟩,
  ⟨525, 513, 8, 10, 60⟩,
  ⟨525, 516, 8, 10, 60⟩,
  ⟨525, 517, 8, 12, 64⟩,
  ⟨525, 520, 8, 12, 58⟩,
  ⟨525, 521, 8, 12, 62⟩]

theorem erdos1011PriceS10A6L7EdgeRange512Keys : erdos1011PriceS10A6L7EdgeRange512Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange512Domain 512 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange512Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange512Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange512 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange512Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange512Keys erdos1011PriceS10A6L7EdgeRange512Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange512
