import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range514Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range514Table : List Erdos1011PriceWitness := [
  ⟨514, 2, 10, 8, 18⟩,
  ⟨514, 512, 8, 10, 18⟩,
  ⟨514, 514, 0, 10, 20⟩,
  ⟨515, 1, 8, 8, 26⟩,
  ⟨515, 2, 8, 8, 26⟩,
  ⟨515, 512, 8, 8, 26⟩,
  ⟨515, 513, 8, 10, 36⟩,
  ⟨515, 514, 8, 10, 36⟩,
  ⟨516, 4, 10, 8, 18⟩,
  ⟨516, 512, 8, 10, 18⟩,
  ⟨516, 516, 0, 10, 20⟩,
  ⟨517, 1, 10, 6, 28⟩,
  ⟨517, 4, 10, 6, 28⟩,
  ⟨517, 5, 10, 8, 36⟩,
  ⟨517, 512, 6, 10, 26⟩,
  ⟨517, 513, 6, 10, 34⟩,
  ⟨517, 516, 6, 10, 34⟩,
  ⟨517, 517, 0, 10, 30⟩,
  ⟨518, 2, 8, 8, 26⟩,
  ⟨518, 4, 8, 8, 26⟩,
  ⟨518, 512, 8, 8, 26⟩,
  ⟨518, 514, 8, 10, 36⟩,
  ⟨518, 516, 8, 10, 36⟩,
  ⟨519, 1, 8, 6, 32⟩,
  ⟨519, 2, 8, 8, 32⟩,
  ⟨519, 4, 8, 6, 32⟩,
  ⟨519, 5, 8, 8, 48⟩,
  ⟨519, 512, 8, 8, 32⟩,
  ⟨519, 513, 8, 8, 50⟩,
  ⟨519, 514, 6, 10, 48⟩,
  ⟨519, 516, 8, 8, 50⟩,
  ⟨519, 517, 8, 10, 54⟩,
  ⟨520, 8, 10, 8, 18⟩,
  ⟨520, 512, 8, 10, 18⟩,
  ⟨520, 520, 0, 10, 20⟩,
  ⟨521, 1, 8, 8, 28⟩,
  ⟨521, 8, 8, 8, 28⟩,
  ⟨521, 9, 8, 8, 36⟩,
  ⟨521, 512, 8, 10, 26⟩,
  ⟨521, 513, 8, 10, 36⟩,
  ⟨521, 520, 8, 10, 36⟩,
  ⟨521, 521, 0, 10, 30⟩,
  ⟨522, 2, 10, 6, 28⟩,
  ⟨522, 8, 10, 6, 28⟩,
  ⟨522, 10, 10, 8, 36⟩,
  ⟨522, 512, 6, 10, 26⟩,
  ⟨522, 514, 6, 10, 34⟩,
  ⟨522, 520, 6, 10, 34⟩,
  ⟨522, 522, 0, 10, 30⟩,
  ⟨523, 1, 8, 8, 34⟩,
  ⟨523, 2, 8, 6, 34⟩,
  ⟨523, 8, 8, 6, 32⟩,
  ⟨523, 9, 8, 8, 50⟩,
  ⟨523, 10, 8, 8, 50⟩,
  ⟨523, 512, 8, 8, 34⟩,
  ⟨523, 513, 6, 10, 46⟩,
  ⟨523, 514, 6, 8, 50⟩,
  ⟨523, 520, 6, 8, 50⟩,
  ⟨523, 521, 6, 10, 50⟩,
  ⟨523, 522, 6, 10, 54⟩,
  ⟨524, 4, 8, 8, 26⟩,
  ⟨524, 8, 8, 8, 26⟩,
  ⟨524, 512, 8, 8, 26⟩,
  ⟨524, 516, 8, 10, 36⟩,
  ⟨524, 520, 8, 10, 36⟩,
  ⟨525, 1, 8, 6, 32⟩,
  ⟨525, 4, 8, 6, 34⟩,
  ⟨525, 5, 8, 8, 50⟩,
  ⟨525, 8, 8, 8, 34⟩,
  ⟨525, 9, 8, 8, 50⟩,
  ⟨525, 512, 8, 8, 34⟩,
  ⟨525, 513, 6, 8, 50⟩,
  ⟨525, 516, 6, 8, 50⟩,
  ⟨525, 517, 6, 10, 54⟩,
  ⟨525, 520, 6, 10, 46⟩,
  ⟨525, 521, 6, 10, 50⟩]

theorem erdos1011PriceS10A5L9Range514Keys : erdos1011PriceS10A5L9Range514Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range514Domain 514 12 := by decide +kernel

theorem erdos1011PriceS10A5L9Range514Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range514Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range514 {R J : Nat}
    (hR : 514 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range514Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range514Keys erdos1011PriceS10A5L9Range514Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range514
