import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange32Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange32Table : List Erdos1011PriceWitness := [
  ⟨32, 32, 0, 14, 14⟩,
  ⟨33, 1, 10, 12, 66⟩,
  ⟨33, 32, 10, 14, 28⟩,
  ⟨33, 33, 0, 14, 28⟩,
  ⟨34, 2, 10, 12, 66⟩,
  ⟨34, 32, 10, 14, 28⟩,
  ⟨34, 34, 0, 14, 28⟩,
  ⟨35, 1, 10, 12, 54⟩,
  ⟨35, 2, 10, 12, 54⟩,
  ⟨35, 32, 10, 12, 42⟩,
  ⟨35, 33, 10, 14, 52⟩,
  ⟨35, 34, 10, 14, 52⟩,
  ⟨36, 4, 10, 12, 66⟩,
  ⟨36, 32, 10, 14, 28⟩,
  ⟨36, 36, 0, 14, 28⟩,
  ⟨37, 1, 10, 10, 64⟩,
  ⟨37, 4, 10, 10, 64⟩,
  ⟨37, 5, 10, 12, 74⟩,
  ⟨37, 32, 10, 14, 38⟩,
  ⟨37, 33, 10, 14, 50⟩,
  ⟨37, 36, 10, 14, 50⟩,
  ⟨37, 37, 0, 14, 42⟩,
  ⟨38, 2, 10, 12, 54⟩,
  ⟨38, 4, 10, 12, 54⟩,
  ⟨38, 32, 10, 12, 42⟩,
  ⟨38, 34, 10, 14, 52⟩,
  ⟨38, 36, 10, 14, 52⟩,
  ⟨39, 1, 10, 10, 52⟩,
  ⟨39, 2, 10, 12, 50⟩,
  ⟨39, 4, 10, 10, 52⟩,
  ⟨39, 5, 10, 12, 72⟩,
  ⟨39, 32, 10, 12, 50⟩,
  ⟨39, 33, 10, 12, 72⟩,
  ⟨39, 34, 10, 12, 72⟩,
  ⟨39, 36, 10, 12, 72⟩,
  ⟨39, 37, 10, 12, 76⟩,
  ⟨40, 8, 10, 12, 66⟩,
  ⟨40, 32, 10, 14, 28⟩,
  ⟨40, 40, 0, 14, 28⟩,
  ⟨41, 1, 10, 10, 64⟩,
  ⟨41, 8, 10, 10, 64⟩,
  ⟨41, 9, 10, 12, 74⟩,
  ⟨41, 32, 10, 14, 38⟩,
  ⟨41, 33, 10, 14, 50⟩,
  ⟨41, 40, 10, 14, 50⟩,
  ⟨41, 41, 0, 14, 42⟩,
  ⟨42, 2, 10, 10, 64⟩,
  ⟨42, 8, 10, 10, 64⟩,
  ⟨42, 10, 10, 12, 74⟩,
  ⟨42, 32, 10, 14, 38⟩,
  ⟨42, 34, 10, 14, 50⟩,
  ⟨42, 40, 10, 14, 50⟩,
  ⟨42, 42, 0, 14, 42⟩,
  ⟨43, 1, 10, 10, 60⟩,
  ⟨43, 2, 10, 10, 60⟩,
  ⟨43, 8, 10, 8, 60⟩,
  ⟨43, 9, 10, 10, 82⟩,
  ⟨43, 10, 10, 10, 82⟩,
  ⟨43, 32, 10, 12, 48⟩,
  ⟨43, 33, 10, 12, 70⟩,
  ⟨43, 34, 10, 12, 70⟩,
  ⟨43, 40, 10, 12, 70⟩,
  ⟨43, 41, 10, 12, 74⟩,
  ⟨43, 42, 10, 12, 74⟩,
  ⟨44, 4, 10, 12, 54⟩,
  ⟨44, 8, 10, 12, 54⟩,
  ⟨44, 32, 10, 12, 42⟩,
  ⟨44, 36, 10, 14, 52⟩,
  ⟨44, 40, 10, 14, 52⟩,
  ⟨45, 1, 10, 8, 60⟩,
  ⟨45, 4, 10, 10, 60⟩,
  ⟨45, 5, 10, 10, 82⟩,
  ⟨45, 8, 10, 10, 60⟩,
  ⟨45, 9, 10, 10, 82⟩,
  ⟨45, 32, 10, 12, 48⟩,
  ⟨45, 33, 10, 12, 70⟩,
  ⟨45, 36, 10, 12, 70⟩,
  ⟨45, 37, 10, 12, 74⟩,
  ⟨45, 40, 10, 12, 70⟩,
  ⟨45, 41, 10, 12, 74⟩]

theorem erdos1011PriceS10A7L5EdgeRange32Keys : erdos1011PriceS10A7L5EdgeRange32Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange32Domain 32 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange32Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange32Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange32 {R J : Nat}
    (hR : 32 ≤ R ∧ R < 46) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange32Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange32Keys erdos1011PriceS10A7L5EdgeRange32Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange32
