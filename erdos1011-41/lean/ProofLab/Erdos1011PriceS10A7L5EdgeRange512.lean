import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange512Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange512Table : List Erdos1011PriceWitness := [
  ⟨512, 512, 0, 14, 14⟩,
  ⟨513, 1, 10, 12, 66⟩,
  ⟨513, 512, 10, 14, 28⟩,
  ⟨513, 513, 0, 14, 28⟩,
  ⟨514, 2, 10, 12, 66⟩,
  ⟨514, 512, 10, 14, 28⟩,
  ⟨514, 514, 0, 14, 28⟩,
  ⟨515, 1, 10, 12, 54⟩,
  ⟨515, 2, 10, 12, 54⟩,
  ⟨515, 512, 10, 12, 42⟩,
  ⟨515, 513, 10, 14, 52⟩,
  ⟨515, 514, 10, 14, 52⟩,
  ⟨516, 4, 10, 12, 66⟩,
  ⟨516, 512, 10, 14, 28⟩,
  ⟨516, 516, 0, 14, 28⟩,
  ⟨517, 1, 10, 10, 64⟩,
  ⟨517, 4, 10, 10, 64⟩,
  ⟨517, 5, 10, 12, 74⟩,
  ⟨517, 512, 10, 14, 38⟩,
  ⟨517, 513, 10, 14, 50⟩,
  ⟨517, 516, 10, 14, 50⟩,
  ⟨517, 517, 0, 14, 42⟩,
  ⟨518, 2, 10, 12, 54⟩,
  ⟨518, 4, 10, 12, 54⟩,
  ⟨518, 512, 10, 12, 42⟩,
  ⟨518, 514, 10, 14, 52⟩,
  ⟨518, 516, 10, 14, 52⟩,
  ⟨519, 1, 10, 10, 52⟩,
  ⟨519, 2, 10, 12, 50⟩,
  ⟨519, 4, 10, 10, 52⟩,
  ⟨519, 5, 10, 12, 72⟩,
  ⟨519, 512, 10, 12, 50⟩,
  ⟨519, 513, 10, 12, 72⟩,
  ⟨519, 514, 10, 12, 72⟩,
  ⟨519, 516, 10, 12, 72⟩,
  ⟨519, 517, 10, 12, 76⟩,
  ⟨520, 8, 10, 12, 66⟩,
  ⟨520, 512, 10, 14, 28⟩,
  ⟨520, 520, 0, 14, 28⟩,
  ⟨521, 1, 10, 10, 64⟩,
  ⟨521, 8, 10, 10, 64⟩,
  ⟨521, 9, 10, 12, 74⟩,
  ⟨521, 512, 10, 14, 38⟩,
  ⟨521, 513, 10, 14, 50⟩,
  ⟨521, 520, 10, 14, 50⟩,
  ⟨521, 521, 0, 14, 42⟩,
  ⟨522, 2, 10, 10, 64⟩,
  ⟨522, 8, 10, 10, 64⟩,
  ⟨522, 10, 10, 12, 74⟩,
  ⟨522, 512, 10, 14, 38⟩,
  ⟨522, 514, 10, 14, 50⟩,
  ⟨522, 520, 10, 14, 50⟩,
  ⟨522, 522, 0, 14, 42⟩,
  ⟨523, 1, 10, 10, 60⟩,
  ⟨523, 2, 10, 10, 60⟩,
  ⟨523, 8, 10, 8, 60⟩,
  ⟨523, 9, 10, 10, 82⟩,
  ⟨523, 10, 10, 10, 82⟩,
  ⟨523, 512, 10, 12, 48⟩,
  ⟨523, 513, 10, 12, 70⟩,
  ⟨523, 514, 10, 12, 70⟩,
  ⟨523, 520, 10, 12, 70⟩,
  ⟨523, 521, 10, 12, 74⟩,
  ⟨523, 522, 10, 12, 74⟩,
  ⟨524, 4, 10, 12, 54⟩,
  ⟨524, 8, 10, 12, 54⟩,
  ⟨524, 512, 10, 12, 42⟩,
  ⟨524, 516, 10, 14, 52⟩,
  ⟨524, 520, 10, 14, 52⟩,
  ⟨525, 1, 10, 8, 60⟩,
  ⟨525, 4, 10, 10, 60⟩,
  ⟨525, 5, 10, 10, 82⟩,
  ⟨525, 8, 10, 10, 60⟩,
  ⟨525, 9, 10, 10, 82⟩,
  ⟨525, 512, 10, 12, 48⟩,
  ⟨525, 513, 10, 12, 70⟩,
  ⟨525, 516, 10, 12, 70⟩,
  ⟨525, 517, 10, 12, 74⟩,
  ⟨525, 520, 10, 12, 70⟩,
  ⟨525, 521, 10, 12, 74⟩]

theorem erdos1011PriceS10A7L5EdgeRange512Keys : erdos1011PriceS10A7L5EdgeRange512Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange512Domain 512 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange512Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange512Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange512 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange512Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange512Keys erdos1011PriceS10A7L5EdgeRange512Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange512
