import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range95Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range95Table : List Erdos1011PriceWitness := [
  ⟨95, 1, 8, 6, 48⟩,
  ⟨95, 2, 6, 8, 48⟩,
  ⟨95, 4, 6, 8, 48⟩,
  ⟨95, 5, 6, 8, 74⟩,
  ⟨95, 8, 6, 8, 48⟩,
  ⟨95, 9, 6, 8, 74⟩,
  ⟨95, 10, 6, 8, 74⟩,
  ⟨95, 16, 8, 6, 46⟩,
  ⟨95, 17, 6, 6, 76⟩,
  ⟨95, 18, 6, 8, 74⟩,
  ⟨95, 20, 6, 8, 74⟩,
  ⟨95, 21, 6, 8, 90⟩,
  ⟨95, 64, 8, 4, 46⟩,
  ⟨95, 65, 6, 6, 74⟩,
  ⟨95, 66, 6, 8, 74⟩,
  ⟨95, 68, 6, 8, 74⟩,
  ⟨95, 69, 6, 8, 88⟩,
  ⟨95, 72, 6, 8, 74⟩,
  ⟨95, 73, 6, 8, 88⟩,
  ⟨95, 74, 6, 8, 90⟩,
  ⟨95, 80, 6, 6, 76⟩,
  ⟨95, 81, 6, 8, 90⟩,
  ⟨95, 82, 6, 8, 90⟩,
  ⟨95, 84, 6, 8, 90⟩,
  ⟨95, 85, 6, 8, 96⟩,
  ⟨96, 32, 10, 10, 20⟩,
  ⟨96, 64, 10, 10, 20⟩,
  ⟨97, 1, 10, 8, 30⟩,
  ⟨97, 32, 10, 10, 30⟩,
  ⟨97, 33, 10, 10, 40⟩,
  ⟨97, 64, 10, 10, 30⟩,
  ⟨97, 65, 8, 10, 40⟩,
  ⟨98, 2, 10, 8, 28⟩,
  ⟨98, 32, 8, 10, 30⟩,
  ⟨98, 34, 8, 10, 40⟩,
  ⟨98, 64, 8, 10, 30⟩,
  ⟨98, 66, 8, 10, 40⟩,
  ⟨99, 1, 8, 8, 36⟩,
  ⟨99, 2, 8, 8, 36⟩,
  ⟨99, 32, 8, 8, 36⟩,
  ⟨99, 33, 8, 10, 54⟩,
  ⟨99, 34, 8, 8, 56⟩,
  ⟨99, 64, 8, 8, 36⟩,
  ⟨99, 65, 8, 10, 52⟩,
  ⟨99, 66, 8, 10, 54⟩,
  ⟨100, 4, 10, 8, 30⟩,
  ⟨100, 32, 10, 10, 30⟩,
  ⟨100, 36, 8, 10, 40⟩,
  ⟨100, 64, 10, 10, 30⟩,
  ⟨100, 68, 10, 10, 40⟩,
  ⟨101, 1, 10, 8, 38⟩,
  ⟨101, 4, 10, 8, 38⟩,
  ⟨101, 5, 8, 8, 58⟩,
  ⟨101, 32, 8, 10, 38⟩,
  ⟨101, 33, 8, 10, 56⟩,
  ⟨101, 36, 8, 8, 56⟩,
  ⟨101, 37, 8, 10, 58⟩,
  ⟨101, 64, 8, 10, 38⟩,
  ⟨101, 65, 8, 8, 56⟩,
  ⟨101, 68, 8, 10, 56⟩,
  ⟨101, 69, 8, 10, 58⟩,
  ⟨102, 2, 8, 8, 36⟩,
  ⟨102, 4, 8, 8, 36⟩,
  ⟨102, 32, 8, 8, 36⟩,
  ⟨102, 34, 8, 10, 54⟩,
  ⟨102, 36, 8, 10, 52⟩,
  ⟨102, 64, 8, 8, 36⟩,
  ⟨102, 66, 8, 8, 56⟩,
  ⟨102, 68, 8, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range95Keys : erdos1011PriceS10A5L9Range95Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range95Domain 95 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range95Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range95Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range95 {R J : Nat}
    (hR : 95 ≤ R ∧ R < 103) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range95Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range95Keys erdos1011PriceS10A5L9Range95Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range95
